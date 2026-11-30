#!/usr/bin/env node
// Independent test transport. The reviewed adapter receives only bare VM builtins.
const fs = require('node:fs');
const vm = require('node:vm');
const input = JSON.parse(fs.readFileSync(0, 'utf8'));
const context = vm.createContext({});
vm.runInContext(fs.readFileSync(process.argv[2], 'utf8'), context, {timeout: 20000});
context.inputJSON = JSON.stringify(input);
const answer = vm.runInContext(`(() => {
  const input = JSON.parse(inputJSON), api = MathFleetWorkerCoordinator;
  const numbers = input.numbers.map(token => {
    try {
      const value = api.parseJSON(token);
      const view = new DataView(new ArrayBuffer(8));
      view.setFloat64(0, value, false);
      const bits = view.getUint32(0, false).toString(16).padStart(8, '0') +
        view.getUint32(4, false).toString(16).padStart(8, '0');
      return {ok: true, content: api.content(value), bits};
    } catch(e) { return {ok: false, error: String(e.message)}; }
  });
  const cases = input.cases.map(c => {
    const before = JSON.stringify(c);
    try {
      let value;
      if (c.method === 'plan') value = api.plan(c.raw, c.action, c.blob, c.head);
      else if (c.method === 'verifyProposal') value = api.verifyProposal(c.proposal, c.raw, c.blob, c.head);
      else if (c.method === 'content') value = api.content(c.input);
      else if (c.method === 'digest') value = api.digest(c.input);
      else if (c.method === 'gitBlobSHA') value = api.gitBlobSHA(c.input);
      else if (c.method === 'timepoint') value = String(api.timepoint(c.input));
      else if (c.method === 'iso') value = api.iso(BigInt(c.input));
      else if (c.method === 'validate') {api.validate(c.input); value = null;}
      else throw Error('unsupported independent test method');
      return {id:c.id, ok:true, value, inputsUnchanged:before === JSON.stringify(c)};
    } catch(e) {return {id:c.id, ok:false, error:String(e.message), inputsUnchanged:before === JSON.stringify(c)};}
  });
  const direct = [];
  for (const [name, value] of [['nan', NaN], ['infinity', Infinity], ['negative_infinity', -Infinity],
      ['unsafe_integer', 9007199254740992], ['negative_zero', -0]]) {
    try {direct.push({name, ok:true, value:api.content(value)});}
    catch(e) {direct.push({name, ok:false, error:String(e.message)});}
  }
  let getterCalls = 0;
  const accessor = Object.defineProperty({}, 'x', {enumerable:true, get(){getterCalls++;return 1.5;}});
  try {api.content(accessor);direct.push({name:'accessor',ok:true,getterCalls});}
  catch(e) {direct.push({name:'accessor',ok:false,getterCalls});}
  return {numbers,cases,direct,capabilities:{DataView:typeof DataView,BigInt:typeof BigInt,
    crypto:typeof crypto,TextEncoder:typeof TextEncoder,require:typeof require,process:typeof process}};
})()`, context, {timeout: 60000});
process.stdout.write(JSON.stringify(answer));
