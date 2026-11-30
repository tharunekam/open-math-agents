#!/usr/bin/env node
// Test harness only. The adapter receives ordinary V8 builtins in a fresh realm.
const fs = require("node:fs");
const vm = require("node:vm");
const [sourcePath] = process.argv.slice(2);
const packet = JSON.parse(fs.readFileSync(0, "utf8"));
const context = vm.createContext({});
vm.runInContext(fs.readFileSync(sourcePath, "utf8"), context, {timeout: 20000});
context.packetText = JSON.stringify(packet);
function executePacket() {
  const packet = JSON.parse(packetText);
  const api = globalThis.MathFleetWorkerCoordinator;
  const numeric = [];
  for (const item of packet.numeric) {
    try {
      const value = api.parseJSON(item.raw);
      const canonical = api.content(value);
      numeric.push({ok:true, canonical, digest:api.digest(value),
        blob:api.gitBlobSHA(canonical)});
    } catch (error) {
      numeric.push({ok:false, error:String(error.message)});
    }
  }
  const plans = [];
  for (const item of packet.plans) {
    const before = JSON.stringify(item);
    try {
      let value;
      if (item.method === "plan") {
        value = api.plan(item.raw, item.action, item.blob, item.head);
      } else {
        value = api.verifyProposal(item.proposal, item.raw, item.blob, item.head);
      }
      plans.push({ok:true, value, inputsUnchanged:before === JSON.stringify(item)});
    } catch (error) {
      plans.push({ok:false, error:String(error.message),
        inputsUnchanged:before === JSON.stringify(item)});
    }
  }
  const special = [];
  const specialValues = [NaN, Infinity, -Infinity, 9007199254740992,
    new Number(1.5), {get x(){throw new Error("accessor must not execute");}},
    [1.5, , 2.5], {x:1.5, toJSON(){return 0;}}];
  for (const value of specialValues) {
    try { api.content(value); special.push(false); } catch (_) { special.push(true); }
  }
  const zero = {x:-0};
  const primitiveZero = {canonical:api.content(zero), inputStillNegativeZero:Object.is(zero.x,-0)};
  return {numeric, plans, special, primitiveZero,
    capabilities:{DataView:typeof DataView, ArrayBuffer:typeof ArrayBuffer,
      BigInt:typeof BigInt, crypto:typeof crypto, TextEncoder:typeof TextEncoder,
      atob:typeof atob, btoa:typeof btoa, structuredClone:typeof structuredClone}};
}
const output = vm.runInContext("(" + executePacket.toString() + ")()", context, {timeout:180000});
process.stdout.write(JSON.stringify(output));
