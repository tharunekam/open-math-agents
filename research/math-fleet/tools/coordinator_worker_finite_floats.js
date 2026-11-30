/*
 * Offline worker-only adapter for research/math-fleet/tools/coordination.py.
 * No imports, filesystem, network, crypto globals, Node APIs, or remote writes.
 * Load this complete file in one JavaScript realm, then use
 * globalThis.MathFleetWorkerCoordinator.plan(rawControlText, action, blobSHA, headSHA).
 *
 * Deliberately narrow: acquire, heartbeat, finish; target:null only. Unsupported
 * input is rejected, never repaired, coerced, stripped, or partially applied.
 * A proposal is NOT a lease: branch-head CAS and exact readback remain mandatory.
 * See COORDINATOR_WORKER.md for the supported JSON/timestamp domain and protocol.
 */
(function installMathFleetWorkerCoordinator(root) {
  "use strict";

  const WORKERS = Array.from({ length: 10 }, (_, i) => "w" + String(i + 1).padStart(2, "0"));
  const STAGES = ["research", "kernel_checked", "official_checked", "submitted", "accepted"];
  const LEASE_SECONDS = 5400;
  const DAY_US = 86400000000n;
  const SECOND_US = 1000000n;
  const MAX_SAFE = 9007199254740991n;
  const PROTOCOL = "If changed: create tree/commit on captured head; update_ref with expected_sha and force=false; read back ref and CONTROL blob. Timeout means UNKNOWN: read back before retry. A failed CAS invalidates this proposal. Publication additionally requires a current live fence and reconciled canonical branch/PR lookup; external GitHub cannot atomically enforce the application fence.";
  const OWN = (object, key) => Object.prototype.hasOwnProperty.call(object, key);

  class CoordinationError extends Error {
    constructor(message) {
      super(message);
      this.name = "CoordinationError";
      this.remote_write_performed = false;
    }
  }

  function requireCondition(condition, message) {
    if (!condition) throw new CoordinationError(message);
  }

  function requireScalarString(value, label) {
    requireCondition(typeof value === "string", (label || "value") + " must be a string");
    for (let i = 0; i < value.length; i += 1) {
      const unit = value.charCodeAt(i);
      if (unit >= 0xd800 && unit <= 0xdbff) {
        const next = value.charCodeAt(i + 1);
        requireCondition(next >= 0xdc00 && next <= 0xdfff, "unpaired Unicode surrogate is unsupported");
        i += 1;
      } else {
        requireCondition(unit < 0xdc00 || unit > 0xdfff, "unpaired Unicode surrogate is unsupported");
      }
    }
    return value;
  }

  // Python's UTF-8 encoder rejects lone surrogates. Do not silently replace them.
  function utf8(text) {
    requireScalarString(text, "UTF-8 input");
    const bytes = [];
    for (let i = 0; i < text.length; i += 1) {
      let point = text.charCodeAt(i);
      if (point >= 0xd800 && point <= 0xdbff) {
        point = 0x10000 + ((point - 0xd800) << 10) + (text.charCodeAt(++i) - 0xdc00);
      }
      if (point < 0x80) bytes.push(point);
      else if (point < 0x800) bytes.push(0xc0 | (point >>> 6), 0x80 | (point & 63));
      else if (point < 0x10000) bytes.push(0xe0 | (point >>> 12), 0x80 | ((point >>> 6) & 63), 0x80 | (point & 63));
      else bytes.push(0xf0 | (point >>> 18), 0x80 | ((point >>> 12) & 63), 0x80 | ((point >>> 6) & 63), 0x80 | (point & 63));
    }
    return bytes;
  }

  function padded(bytes) {
    const output = bytes.slice();
    const bits = BigInt(bytes.length) * 8n;
    output.push(0x80);
    while (output.length % 64 !== 56) output.push(0);
    for (let shift = 56n; shift >= 0n; shift -= 8n) output.push(Number((bits >> shift) & 255n));
    return output;
  }

  function hexWords(words) {
    return words.map(value => (value >>> 0).toString(16).padStart(8, "0")).join("");
  }

  function wordAt(bytes, index) {
    return ((bytes[index] << 24) | (bytes[index + 1] << 16) | (bytes[index + 2] << 8) | bytes[index + 3]) >>> 0;
  }

  function sha1Bytes(bytes) {
    const data = padded(bytes);
    const words = new Array(80);
    const rotate = (word, count) => ((word << count) | (word >>> (32 - count))) >>> 0;
    let h0 = 0x67452301, h1 = 0xefcdab89, h2 = 0x98badcfe, h3 = 0x10325476, h4 = 0xc3d2e1f0;
    for (let offset = 0; offset < data.length; offset += 64) {
      for (let i = 0; i < 16; i += 1) words[i] = wordAt(data, offset + 4 * i);
      for (let i = 16; i < 80; i += 1) words[i] = rotate(words[i - 3] ^ words[i - 8] ^ words[i - 14] ^ words[i - 16], 1);
      let a = h0, b = h1, c = h2, d = h3, e = h4;
      for (let i = 0; i < 80; i += 1) {
        let f, k;
        if (i < 20) { f = (b & c) | (~b & d); k = 0x5a827999; }
        else if (i < 40) { f = b ^ c ^ d; k = 0x6ed9eba1; }
        else if (i < 60) { f = (b & c) | (b & d) | (c & d); k = 0x8f1bbcdc; }
        else { f = b ^ c ^ d; k = 0xca62c1d6; }
        const next = (rotate(a, 5) + f + e + k + words[i]) >>> 0;
        e = d; d = c; c = rotate(b, 30); b = a; a = next;
      }
      h0 = (h0 + a) >>> 0; h1 = (h1 + b) >>> 0; h2 = (h2 + c) >>> 0;
      h3 = (h3 + d) >>> 0; h4 = (h4 + e) >>> 0;
    }
    return hexWords([h0, h1, h2, h3, h4]);
  }

  const SHA256_K = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  ];

  function sha256Bytes(bytes) {
    const data = padded(bytes);
    const words = new Array(64);
    const rotate = (word, count) => (word >>> count) | (word << (32 - count));
    const h = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    for (let offset = 0; offset < data.length; offset += 64) {
      for (let i = 0; i < 16; i += 1) words[i] = wordAt(data, offset + i * 4);
      for (let i = 16; i < 64; i += 1) {
        const x = words[i - 15], y = words[i - 2];
        const s0 = rotate(x, 7) ^ rotate(x, 18) ^ (x >>> 3);
        const s1 = rotate(y, 17) ^ rotate(y, 19) ^ (y >>> 10);
        words[i] = (words[i - 16] + s0 + words[i - 7] + s1) >>> 0;
      }
      let [a, b, c, d, e, f, g, q] = h;
      for (let i = 0; i < 64; i += 1) {
        const s1 = rotate(e, 6) ^ rotate(e, 11) ^ rotate(e, 25);
        const choose = (e & f) ^ (~e & g);
        const first = (q + s1 + choose + SHA256_K[i] + words[i]) >>> 0;
        const s0 = rotate(a, 2) ^ rotate(a, 13) ^ rotate(a, 22);
        const majority = (a & b) ^ (a & c) ^ (b & c);
        const second = (s0 + majority) >>> 0;
        q = g; g = f; f = e; e = (d + first) >>> 0;
        d = c; c = b; b = a; a = (first + second) >>> 0;
      }
      const next = [a, b, c, d, e, f, g, q];
      for (let i = 0; i < 8; i += 1) h[i] = (h[i] + next[i]) >>> 0;
    }
    return hexWords(h);
  }

  function sha1(text) { return sha1Bytes(utf8(text)); }
  function sha256(text) { return sha256Bytes(utf8(text)); }
  function gitBlobSHA(text) {
    const bytes = utf8(text);
    return sha1Bytes(utf8("blob " + bytes.length + "\0").concat(bytes));
  }

  // Parse without JSON.parse's duplicate-key loss or IEEE-754 integer rounding.
  function parseJSON(raw) {
    requireScalarString(raw, "JSON input");
    let position = 0;
    const whitespace = () => { while (position < raw.length && /[ \t\r\n]/.test(raw[position])) position += 1; };
    const fail = message => { throw new CoordinationError(message + " at JSON offset " + position); };
    function string() {
      const start = position;
      position += 1;
      let escaped = false;
      while (position < raw.length) {
        const character = raw[position++];
        if (!escaped && character === '"') {
          let value;
          try { value = JSON.parse(raw.slice(start, position)); } catch (_) { fail("invalid JSON string"); }
          return requireScalarString(value, "JSON string");
        }
        if (!escaped && character.charCodeAt(0) < 32) fail("unescaped JSON control character");
        if (!escaped && character === "\\") escaped = true;
        else escaped = false;
      }
      fail("unterminated JSON string");
    }
    function value() {
      whitespace();
      const first = raw[position];
      if (first === '"') return string();
      if (first === "{") {
        position += 1; whitespace();
        const object = Object.create(null);
        if (raw[position] === "}") { position += 1; return object; }
        while (true) {
          if (raw[position] !== '"') fail("expected JSON object key");
          const key = string();
          if (OWN(object, key)) fail("duplicate JSON object key " + JSON.stringify(key));
          whitespace();
          if (raw[position++] !== ":") fail("expected JSON colon");
          object[key] = value(); whitespace();
          const next = raw[position++];
          if (next === "}") return object;
          if (next !== ",") fail("expected JSON comma or closing brace");
          whitespace();
        }
      }
      if (first === "[") {
        position += 1; whitespace();
        const array = [];
        if (raw[position] === "]") { position += 1; return array; }
        while (true) {
          array.push(value()); whitespace();
          const next = raw[position++];
          if (next === "]") return array;
          if (next !== ",") fail("expected JSON comma or closing bracket");
        }
      }
      for (const [token, parsed] of [["true", true], ["false", false], ["null", null]]) {
        if (raw.slice(position, position + token.length) === token) { position += token.length; return parsed; }
      }
      const match = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(raw.slice(position));
      if (!match) fail("invalid JSON value");
      position += match[0].length;
      if (/[.eE]/.test(raw[position] || " ")) fail("invalid JSON numeric token");
      if (/[.eE]/.test(match[0])) {
        const number = Number(match[0]);
        if (!Number.isFinite(number)) fail("non-finite JSON float is unsupported");
        // A Number cannot preserve Python's float-versus-int identity at an
        // integral value, including signed zero and underflow to zero.
        if (Number.isInteger(number)) fail("integer-valued JSON float is unsupported; Python numeric type would be lost");
        return number;
      }
      const integer = BigInt(match[0]);
      if (integer < -MAX_SAFE || integer > MAX_SAFE) fail("unsafe JSON integer is unsupported");
      return Number(integer);
    }
    let result;
    try { result = value(); } catch (error) {
      if (error instanceof RangeError) throw new CoordinationError("JSON nesting exceeds this runtime's safe depth");
      throw error;
    }
    whitespace();
    if (position !== raw.length) fail("unexpected trailing JSON data");
    return result;
  }

  function plainObject(value) {
    if (value === null || typeof value !== "object" || Array.isArray(value)) return false;
    const prototype = Object.getPrototypeOf(value);
    if (prototype === null) return true;
    // Also accept plain objects from a different JavaScript realm.
    const constructor = Object.getOwnPropertyDescriptor(prototype, "constructor");
    return Object.getPrototypeOf(prototype) === null && constructor && OWN(constructor, "value") &&
      typeof constructor.value === "function" && constructor.value.name === "Object";
  }

  function cloneJSON(input) {
    const ancestors = new Set();
    function copy(value) {
      if (value === null || typeof value === "boolean") return value;
      if (typeof value === "string") return requireScalarString(value, "JSON string");
      if (typeof value === "number") {
        requireCondition(Number.isFinite(value), "non-finite JSON numbers are unsupported");
        if (Number.isInteger(value)) {
          requireCondition(Number.isSafeInteger(value), "unsafe JSON integer is unsupported");
          return value === 0 ? 0 : value;
        }
        return value;
      }
      requireCondition(Array.isArray(value) || plainObject(value), "only plain JSON values are supported");
      requireCondition(!ancestors.has(value), "cyclic JSON value is unsupported");
      requireCondition(Object.getOwnPropertySymbols(value).length === 0, "symbol JSON properties are unsupported");
      ancestors.add(value);
      let output;
      if (Array.isArray(value)) {
        const names = Object.getOwnPropertyNames(value);
        requireCondition(names.length === value.length + 1, "sparse or extended JSON array is unsupported");
        output = [];
        for (let i = 0; i < value.length; i += 1) {
          const descriptor = Object.getOwnPropertyDescriptor(value, String(i));
          requireCondition(descriptor && OWN(descriptor, "value") && descriptor.enumerable, "JSON array must contain data values");
          output.push(copy(descriptor.value));
        }
      } else {
        output = Object.create(null);
        for (const key of Object.getOwnPropertyNames(value)) {
          requireScalarString(key, "JSON object key");
          const descriptor = Object.getOwnPropertyDescriptor(value, key);
          requireCondition(OWN(descriptor, "value") && descriptor.enumerable, "JSON object must contain enumerable data values");
          output[key] = copy(descriptor.value);
        }
      }
      ancestors.delete(value);
      return output;
    }
    try { return copy(input); } catch (error) {
      if (error instanceof RangeError) throw new CoordinationError("JSON nesting exceeds this runtime's safe depth");
      throw error;
    }
  }

  const FLOAT_VIEW = new DataView(new ArrayBuffer(8));
  const DECIMAL_POWERS = [1n];

  function powerOfTen(exponent) {
    requireCondition(Number.isInteger(exponent) && exponent >= 0 && exponent <= 400,
      "float decimal scale is outside the supported binary64 domain");
    while (DECIMAL_POWERS.length <= exponent) {
      DECIMAL_POWERS.push(DECIMAL_POWERS[DECIMAL_POWERS.length - 1] * 10n);
    }
    return DECIMAL_POWERS[exponent];
  }

  // Shortest round-trip decimal, nearest to the exact binary64 value, with
  // even final significand on a decimal tie. All interval decisions are exact.
  // Integral float tokens are rejected at parsing: plain Number cannot retain
  // Python's distinction between e.g. 1 and 1.0. This function handles only
  // finite, non-integral values, including either sign of every subnormal.
  function pythonFloat(value) {
    requireCondition(Number.isFinite(value) && !Number.isInteger(value),
      "float formatter requires a finite non-integral binary64 value");
    const negative = value < 0, magnitude = negative ? -value : value;
    FLOAT_VIEW.setFloat64(0, magnitude, false);
    const high = FLOAT_VIEW.getUint32(0, false), low = FLOAT_VIEW.getUint32(4, false);
    const exponentBits = (high >>> 20) & 0x7ff;
    const fraction = (BigInt(high & 0xfffff) << 32n) | BigInt(low);
    const significand = exponentBits === 0 ? fraction : (1n << 52n) + fraction;
    const binaryExponent = exponentBits === 0 ? -1074 : exponentBits - 1075;
    // Midpoints between adjacent binary64 values. At a normal power of two
    // above the smallest normal, the preceding spacing is half the next one.
    const center = significand * 4n;
    const lower = center - (fraction === 0n && exponentBits > 1 ? 1n : 2n);
    const upper = center + 2n;
    const denominator = 1n << BigInt(2 - binaryExponent);
    const closed = (significand & 1n) === 0n;

    function comparePower(exponent) {
      const left = exponent < 0 ? center * powerOfTen(-exponent) : center;
      const right = exponent < 0 ? denominator : denominator * powerOfTen(exponent);
      return left < right ? -1 : left > right ? 1 : 0;
    }

    // Decimal digit lengths put floor(log10(value)) within one of this guess;
    // use exact rational comparisons, not a rounded Math.log10 result.
    let decimalExponent = center.toString().length - denominator.toString().length;
    while (comparePower(decimalExponent) < 0) decimalExponent -= 1;
    while (comparePower(decimalExponent + 1) >= 0) decimalExponent += 1;

    for (let precision = 1; precision <= 17; precision += 1) {
      let scale = decimalExponent - precision + 1;
      let lo = lower, hi = upper, exact = center, divisor = denominator;
      if (scale < 0) {
        const multiple = powerOfTen(-scale);
        lo *= multiple; hi *= multiple; exact *= multiple;
      } else {
        divisor *= powerOfTen(scale);
      }
      const minimum = closed ? (lo + divisor - 1n) / divisor : lo / divisor + 1n;
      const maximum = closed ? hi / divisor : (hi - 1n) / divisor;
      if (minimum > maximum) continue;

      // Select the nearest admissible decimal grid point; a closest grid point
      // outside the asymmetric interval is clamped to its admissible endpoint.
      let digits = exact / divisor;
      const remainder = exact % divisor;
      if (remainder * 2n > divisor ||
          (remainder * 2n === divisor && (digits & 1n) === 1n)) digits += 1n;
      if (digits < minimum) digits = minimum;
      if (digits > maximum) digits = maximum;
      while (digits % 10n === 0n) { digits /= 10n; scale += 1; }

      const text = digits.toString();
      const scientificExponent = scale + text.length - 1;
      let result;
      // Python repr uses fixed notation for exponents -4 through 15 inclusive.
      if (scientificExponent < -4 || scientificExponent >= 16) {
        result = text[0] + (text.length > 1 ? "." + text.slice(1) : "") +
          "e" + (scientificExponent < 0 ? "-" : "+") +
          String(Math.abs(scientificExponent)).padStart(2, "0");
      } else {
        const point = text.length + scale;
        if (point <= 0) result = "0." + "0".repeat(-point) + text;
        else if (point < text.length) result = text.slice(0, point) + "." + text.slice(point);
        else result = text + "0".repeat(point - text.length) + ".0";
      }
      return (negative ? "-" : "") + result;
    }
    throw new CoordinationError("binary64 value has no supported shortest decimal");
  }

  function unicodeCompare(left, right) {
    let a = 0, b = 0;
    while (a < left.length && b < right.length) {
      const x = left.codePointAt(a), y = right.codePointAt(b);
      if (x !== y) return x < y ? -1 : 1;
      a += x > 0xffff ? 2 : 1;
      b += y > 0xffff ? 2 : 1;
    }
    return a === left.length ? (b === right.length ? 0 : -1) : 1;
  }

  // JSON.stringify is used only for a checked scalar string, never for objects.
  // Object keys must sort by Unicode code point, not JavaScript UTF-16 order.
  function encodeJSON(value, depth) {
    if (value === null) return "null";
    if (typeof value === "string") return JSON.stringify(value);
    if (typeof value === "boolean") return String(value);
    if (typeof value === "number") return Number.isInteger(value) ? String(value) : pythonFloat(value);
    const indent = "  ".repeat(depth), childIndent = indent + "  ";
    if (Array.isArray(value)) {
      if (value.length === 0) return "[]";
      return "[\n" + value.map(item => childIndent + encodeJSON(item, depth + 1)).join(",\n") + "\n" + indent + "]";
    }
    const keys = Object.keys(value).sort(unicodeCompare);
    if (keys.length === 0) return "{}";
    return "{\n" + keys.map(key => childIndent + JSON.stringify(key) + ": " + encodeJSON(value[key], depth + 1)).join(",\n") + "\n" + indent + "}";
  }

  function content(value) { return encodeJSON(cloneJSON(value), 0) + "\n"; }
  function digest(state) { return sha256(content(state)); }
  function equalJSON(left, right) { return content(left) === content(right); }

  function daysBeforeYear(year) {
    const previous = BigInt(year - 1);
    return 365n * previous + previous / 4n - previous / 100n + previous / 400n;
  }

  const END_US = daysBeforeYear(10000) * DAY_US;
  const leap = year => year % 4 === 0 && (year % 100 !== 0 || year % 400 === 0);
  const monthDays = year => [31, leap(year) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  const fractionUS = value => BigInt(((value || "") + "000000").slice(0, 6));

  function clockParts(text, offset) {
    const fraction = /^([^.,]+)(?:[.,]([0-9]+))?$/.exec(text);
    requireCondition(fraction, "invalid ISO timestamp");
    const clock = fraction[1];
    let match;
    if (clock.includes(":")) match = /^([0-9]{2}):([0-9]{2})(?::([0-9]{2}))?$/.exec(clock);
    else match = /^([0-9]{2})(?:([0-9]{2})(?:([0-9]{2}))?)?$/.exec(clock);
    requireCondition(match, "invalid ISO timestamp");
    const hour = Number(match[1]), minute = Number(match[2] || 0), second = Number(match[3] || 0);
    if (!offset) requireCondition(hour <= 23 && minute <= 59 && second <= 59, "invalid ISO timestamp");
    const whole = BigInt(hour * 3600 + minute * 60 + second) * SECOND_US;
    // datetime.fromisoformat treats a zero whole-second offset as UTC, even
    // when its spelling includes a nonzero fractional component.
    const micros = offset && whole === 0n ? 0n : fractionUS(fraction[2]);
    const result = whole + micros;
    if (offset) requireCondition(result < DAY_US, "invalid ISO timestamp");
    return result;
  }

  // Calendar dates, extended or basic clock, timezone Z or signed ISO offset.
  // Deliberately reject week/ordinal/basic dates instead of guessing semantics.
  function timepoint(value) {
    requireCondition(typeof value === "string", "timestamp must be an ISO string");
    requireScalarString(value, "timestamp");
    const match = /^([0-9]{4})-([0-9]{2})-([0-9]{2})([^Z])(.+)$/u.exec(value);
    requireCondition(match, "invalid or unsupported ISO timestamp");
    const year = Number(match[1]), month = Number(match[2]), day = Number(match[3]);
    requireCondition(year >= 1 && year <= 9999 && month >= 1 && month <= 12, "invalid ISO timestamp");
    const lengths = monthDays(year);
    requireCondition(day >= 1 && day <= lengths[month - 1], "invalid ISO timestamp");
    let clock = match[5], offset = 0n;
    if (clock.endsWith("Z")) {
      clock = clock.slice(0, -1);
    } else {
      const separator = clock.search(/[+-]/);
      requireCondition(separator >= 0, "timestamp must include timezone");
      const sign = clock[separator] === "+" ? 1n : -1n;
      offset = sign * clockParts(clock.slice(separator + 1), true);
      clock = clock.slice(0, separator);
    }
    const clockUS = clockParts(clock, false);
    let days = daysBeforeYear(year) + BigInt(day - 1);
    for (let i = 0; i < month - 1; i += 1) days += BigInt(lengths[i]);
    const result = days * DAY_US + clockUS - offset;
    requireCondition(result >= 0n && result < END_US, "timestamp UTC normalization is outside years 0001..9999");
    return result;
  }

  function iso(value) {
    requireCondition(typeof value === "bigint" && value >= 0n && value < END_US, "timestamp is outside years 0001..9999");
    const dayNumber = value / DAY_US;
    let lower = 1, upper = 10000;
    while (lower + 1 < upper) {
      const middle = Math.floor((lower + upper) / 2);
      if (daysBeforeYear(middle) <= dayNumber) lower = middle;
      else upper = middle;
    }
    const year = lower;
    let remaining = Number(dayNumber - daysBeforeYear(year)), month = 1;
    const lengths = monthDays(year);
    while (remaining >= lengths[month - 1]) remaining -= lengths[month++ - 1];
    const clock = value % DAY_US;
    const hour = clock / (3600n * SECOND_US);
    const minute = clock / (60n * SECOND_US) % 60n;
    const second = clock / SECOND_US % 60n;
    const microseconds = clock % SECOND_US;
    const two = number => String(number).padStart(2, "0");
    return String(year).padStart(4, "0") + "-" + two(month) + "-" + two(remaining + 1) + "T" +
      two(hour) + ":" + two(minute) + ":" + two(second) +
      (microseconds ? "." + String(microseconds).padStart(6, "0") : "") + "Z";
  }

  function object(value, message) { requireCondition(plainObject(value), message); return value; }
  function nonnegativeInteger(value) { return Number.isSafeInteger(value) && value >= 0; }
  function checkHash(value, length, label) {
    requireCondition(typeof value === "string" && new RegExp("^[0-9a-f]{" + length + "}$").test(value), "invalid " + label);
  }

  function targetID(value) {
    requireCondition(typeof value === "string" && Array.from(value).length > 0 && Array.from(value).length <= 1024 &&
      !/[\u0000-\u001f/\\]/.test(value), "invalid exact target ID");
    return value;
  }

  function live(lease, now) { return lease !== null && timepoint(lease.expires_at) > now; }

  // All original validate() invariants, plus explicit structural/type checks so
  // malformed Python truthiness edge cases cannot widen this adapter's domain.
  function validateState(state) {
    object(state, "control state must be an object");
    requireCondition(state.schema_version === 1, "unsupported control schema");
    requireCondition(nonnegativeInteger(state.revision), "invalid revision");
    requireCondition(equalJSON(state.config, { worker_count: 10, lease_seconds: LEASE_SECONDS, heartbeat_seconds: 600 }), "unexpected config");
    object(state.workers, "expected ten worker records");
    requireCondition(equalJSON(Object.keys(state.workers).sort(), WORKERS), "expected ten worker records");
    object(state.deployment, "missing deployment readiness");
    requireCondition(typeof state.deployment.ready === "boolean", "missing deployment readiness");
    object(state.targets, "targets must be an object");
    object(state.assignments, "assignments must be an object");
    requireCondition(Array.isArray(state.events), "events must be an array");
    const updated = timepoint(state.updated_at);
    for (const worker of WORKERS) {
      const record = object(state.workers[worker], "invalid worker record");
      requireCondition(nonnegativeInteger(record.generation), "invalid worker generation");
      requireCondition(OWN(record, "lease") && (record.lease === null || plainObject(record.lease)), "invalid worker lease");
      const lease = record.lease;
      if (lease !== null) {
        requireCondition(nonnegativeInteger(lease.worker_generation) && lease.worker_generation === record.generation, "worker generation mismatch");
        requireCondition(typeof lease.run_id === "string" && lease.run_id.length > 0, "invalid worker lease run_id");
        requireCondition(OWN(lease, "target"), "missing worker lease target");
        if (lease.target !== null) targetID(lease.target);
        if (live(lease, updated) && lease.target !== null) {
          const paired = OWN(state.targets, lease.target) && state.targets[lease.target] && state.targets[lease.target].lease;
          requireCondition(plainObject(paired) && paired.worker === worker &&
            ["run_id", "worker_generation", "expires_at"].every(key => paired[key] === lease[key]), "live worker target backlink mismatch");
        }
      }
    }
    for (const tid of Object.keys(state.targets)) {
      targetID(tid);
      const record = object(state.targets[tid], "invalid target record");
      requireCondition(nonnegativeInteger(record.generation), "invalid target generation");
      const lease = OWN(record, "lease") ? record.lease : null;
      requireCondition(lease === null || plainObject(lease), "invalid target lease");
      if (lease !== null) {
        requireCondition(nonnegativeInteger(lease.target_generation) && lease.target_generation === record.generation, "target generation mismatch");
        const owner = typeof lease.worker === "string" && OWN(state.workers, lease.worker) && state.workers[lease.worker].lease;
        requireCondition(plainObject(owner) && ["run_id", "worker_generation", "expires_at"].every(key => owner[key] === lease[key]) &&
          owner.target === tid, "orphan or inconsistent target lease");
      }
      if (OWN(record, "record") && record.record !== null) {
        object(record.record, "invalid result record");
        requireCondition(STAGES.includes(record.record.stage), "invalid result stage");
      }
    }
    for (const tid of Object.keys(state.assignments)) {
      targetID(tid);
      requireCondition(WORKERS.includes(state.assignments[tid]), "invalid assignment");
    }
    return true;
  }

  function validate(state) { return validateState(cloneJSON(state)); }

  function actionObject(input) {
    const action = typeof input === "string" ? parseJSON(input) : cloneJSON(input);
    object(action, "action must be an object");
    requireCondition(["acquire", "heartbeat", "finish"].includes(action.op), "unsupported operation: worker adapter supports acquire, heartbeat, finish only");
    requireCondition(!OWN(action, "target") || action.target === null, "worker adapter requires target:null");
    const allowed = ["op", "now", "worker", "run_id", "worker_generation", "target", "reason"];
    requireCondition(Object.keys(action).every(key => allowed.includes(key)), "unsupported action field; target and publication operations require coordination.py");
    requireCondition(WORKERS.includes(action.worker), "unknown worker");
    if (OWN(action, "worker_generation")) requireCondition(nonnegativeInteger(action.worker_generation), "invalid worker fence");
    return action;
  }

  function pythonTruthy(value) {
    if (value === null || value === undefined || value === false) return false;
    if (typeof value === "number") return value !== 0;
    if (typeof value === "string" || Array.isArray(value)) return value.length !== 0;
    return Object.keys(value).length !== 0;
  }

  function transition(original, action) {
    validateState(original);
    const state = cloneJSON(original);
    const now = timepoint(action.now);
    requireCondition(now >= timepoint(state.updated_at), "clock regressed; refresh clock and snapshot");
    const worker = action.worker, op = action.op;
    const record = state.workers[worker];
    // Reject even an expired, busy, or deployment-blocked target lease. Recovery
    // could otherwise invoke Python's drop_target and mutate exact-target state.
    requireCondition(record.lease === null || record.lease.target === null, "worker has a target lease; use coordination.py");
    if (op === "acquire") {
      requireCondition(typeof action.run_id === "string" && action.run_id.length > 0, "worker and unique run_id required");
      if (!state.deployment.ready) return [state, { outcome: "deployment_not_ready", changed: false }];
      if (live(record.lease, now)) {
        return [state, { outcome: record.lease.run_id === action.run_id ? "already_owned" : "busy", changed: false, lease: record.lease }];
      }
      requireCondition(record.generation < Number.MAX_SAFE_INTEGER, "worker generation increment exceeds safe integer domain");
      record.generation += 1;
      record.lease = {
        run_id: action.run_id, worker_generation: record.generation, target: null,
        started_at: iso(now), heartbeat_at: iso(now), expires_at: iso(now + BigInt(LEASE_SECONDS) * SECOND_US)
      };
    } else {
      requireCondition(state.deployment.ready, "deployment not ready");
      const lease = record.lease;
      requireCondition(live(lease, now), "worker lease expired or absent; acquire a new generation");
      requireCondition(lease.run_id === action.run_id && lease.worker_generation === action.worker_generation, "stale worker fence");
      if (op === "heartbeat") {
        lease.heartbeat_at = iso(now);
        lease.expires_at = iso(now + BigInt(LEASE_SECONDS) * SECOND_US);
      } else {
        requireCondition(pythonTruthy(action.reason), "release reason required");
        record.lease = null;
      }
    }
    requireCondition(state.revision < Number.MAX_SAFE_INTEGER, "revision increment exceeds safe integer domain");
    state.revision += 1;
    state.updated_at = iso(now);
    state.events = state.events.concat([{
      revision: state.revision, at: iso(now), op, worker,
      run_id: OWN(action, "run_id") ? action.run_id : null,
      target: OWN(action, "target") ? action.target : null
    }]).slice(-100);
    validateState(state);
    return [state, { outcome: "planned", changed: true, worker: state.workers[worker], target: null }];
  }

  function readSnapshot(rawControlText, blobSHA, headSHA) {
    checkHash(blobSHA, 40, "CONTROL blob SHA");
    checkHash(headSHA, 40, "branch head SHA");
    requireCondition(gitBlobSHA(rawControlText) === blobSHA, "local CONTROL bytes do not match fetched blob SHA; do not reformat the snapshot");
    return object(parseJSON(rawControlText), "control state must be an object");
  }

  function buildPlan(state, action, blobSHA, headSHA) {
    const [proposed, result] = transition(state, action);
    const encoded = content(proposed);
    return {
      schema_version: 1,
      requires: { control_blob_sha: blobSHA, branch_head_sha: headSHA, state_revision: state.revision, state_sha256: digest(state) },
      action, result, proposed_state: proposed, proposed_content: encoded,
      confirmation: { control_blob_sha: gitBlobSHA(encoded), state_sha256: sha256(encoded), state_revision: proposed.revision },
      remote_write_performed: false, protocol: PROTOCOL
    };
  }

  function plan(rawControlText, action, blobSHA, headSHA) {
    const state = readSnapshot(rawControlText, blobSHA, headSHA);
    return buildPlan(state, actionObject(action), blobSHA, headSHA);
  }

  function verifyProposal(proposalInput, rawControlText, blobSHA, headSHA) {
    const current = readSnapshot(rawControlText, blobSHA, headSHA);
    const proposal = typeof proposalInput === "string" ? parseJSON(proposalInput) : cloneJSON(proposalInput);
    object(proposal, "proposal must be an object");
    const expected = { control_blob_sha: blobSHA, branch_head_sha: headSHA, state_revision: current.revision, state_sha256: digest(current) };
    requireCondition(OWN(proposal, "requires") && equalJSON(proposal.requires, expected), "CAS precondition changed; re-read and re-plan");
    const rebuilt = buildPlan(current, actionObject(proposal.action), blobSHA, headSHA);
    requireCondition(equalJSON(proposal, rebuilt), "proposal content or evidence was altered");
    return { valid_for_snapshot: true, remote_write_performed: false, requires_remote_cas_and_readback: true };
  }

  root.MathFleetWorkerCoordinator = Object.freeze({
    plan, verifyProposal, content, digest, gitBlobSHA, validate,
    parseJSON, timepoint, iso, sha1, sha256, CoordinationError
  });
})(globalThis);
