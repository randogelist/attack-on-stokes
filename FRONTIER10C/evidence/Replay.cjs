'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const child = require('node:child_process');
const normalized = s => s.replace(/\r\n/g, '\n').trimEnd();
for (const name of ['Check','Recover','Gate','Prefix','JetCheck']) {
  const cmd = path.join(__dirname, name + '.cjs');
  const expected = fs.readFileSync(path.join(__dirname, name + '.txt'), 'utf8');
  const out = child.execFileSync(process.execPath, [cmd], {encoding:'utf8'});
  assert.equal(normalized(out), normalized(expected), name + ' output differs');
  console.log(normalized(out));
}
console.log('All five finite reports reproduced exactly.');
