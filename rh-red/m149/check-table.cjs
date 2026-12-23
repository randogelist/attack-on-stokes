// Compare the literal Lean array to the seven CSV fields in order.
// This is a source consistency check, independent of compiling the theorem.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const read = f => fs.readFileSync(path.join(__dirname, f), 'utf8').replace(/\r\n/g, '\n');
const lean = read('../RHRed/GIGAGP/M149Proof/Machine.lean');
const array = lean.match(/^def table : Array \(Action × Action\) := #\[\n([\s\S]*?)^\]$/m);
assert.ok(array, 'expected literal table');
const lines = array[1].trimEnd().split('\n');
assert.equal(lines.length, 149);
const csv = read('Dirichlet_GRH_149.csv').trimEnd().split('\n');
assert.equal(csv.shift(), 'state,write_0,move_0,next_0,write_1,move_1,next_1');
assert.equal(csv.length, 149);
const action = '⟨(false|true), (false|true), (none|some [0-9]+)⟩';
const pair = new RegExp('^  \\(' + action + ', ' + action + '\\)(,?) -- ([0-9]+)$');
for (const [i, line] of lines.entries()) {
  const match = pair.exec(line);
  assert.ok(match, 'unrecognized Lean row ' + i);
  assert.equal(match[7], i === 148 ? '' : ',');
  assert.equal(match[8], String(i));
  const fields = [i];
  for (const k of [1, 4]) {
    fields.push(Number(match[k] === 'true'), match[k+1] === 'true' ? 'R' : 'L',
      match[k+2] === 'none' ? 'H' : match[k+2].slice(5));
  }
  assert.equal(fields.join(','), csv[i], 'CSV mismatch at row ' + i);
}
console.log('All 149 literal Lean rows match the CSV, including both actions per row.');
