// Compare the formal table to the source file and test independent small traces.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const source = process.argv[2] ?? path.join(__dirname, 'GIGA_GP_40.tsv');
const [header, ...tsv] = fs.readFileSync(source, 'utf8').trim().split(/\r?\n/);
assert.equal(header, 'state\tread\twrite\tmove\tnext');
const binary = fs.readFileSync(path.join(__dirname, '../RHRed/GIGAGP/M40/Binary.lean'),'utf8');
const machine = [...binary.matchAll(/⟨(true|false), (true|false), \.(work \d+|yes|no)⟩/g)]
  .map(([,w,d,z],i) => [i>>1,i%2,+(w==='true'),d==='true'?'R':'L',
    z.startsWith('work ')?Number(z.slice(5)):z.toUpperCase()]);
assert.equal(machine.length,80);
assert.deepEqual(machine.map(line=>line.join('\t')),tsv);
function execute(input) {
  const tape = new Set([...input].map((x,i)=>x==='1'?i:null).filter(i=>i!==null));
  let pos=0, state=0, time=0;
  while (typeof state === 'number') {
    const [, , w,d,t]=machine[2*state+Number(tape.has(pos))];
    if (w) tape.add(pos); else tape.delete(pos);
    pos += d==='R'?1:-1; state=t;
    if (++time>10000000) throw Error('test step cap');
  }
  return [state,time];
}
assert.deepEqual(execute(''),['YES',11]);
console.log('80 binary instructions agree. Blank tape',execute(''));
const empty = execute('001001010');
assert.equal(empty[0], 'NO');
console.log('b=2 with empty table', empty);
let yes=0,no=0;
for(let a=0;a<=7;a++)for(let e=0;e<=9;e++) {
  const [out]=execute('001'.repeat(2**a)+'010001001011'+'001'.repeat(e)+'010');
  assert.equal(out,a<=e?'YES':'NO');
  if (out==='YES') yes++; else no++;
}
console.log('Singleton samples', {yes,no});

// Run each three-bit move until the head first leaves the block.
const blocks = fs.readFileSync(path.join(__dirname, 'simulation_40.tsv'), 'utf8')
  .trim().split(/\r?\n/).slice(1).map(row => row.split('\t'));
assert.equal(blocks.length, 55);
const phases = new Map([['YES', 'YES'], ['NO', 'NO']]);
for (const [phase, q, entry] of blocks) {
  assert.ok(['left', 'right'].includes(entry));
  if (phases.has(phase)) assert.equal(phases.get(phase), Number(q));
  phases.set(phase, Number(q));
}
for (const [phase, q, entry, read, write, move, next] of blocks) {
  assert.ok(phases.has(next));
  assert.match(read, /^[01]{3}$/);
  assert.match(write, /^[01]{3}$/);
  const bits = [...read].map(Number);
  let head = entry === 'left' ? 0 : 2;
  let state = Number(q);
  const seen = new Set();
  while (head >= 0 && head < 3) {
    const key = [state, head, ...bits].join(',');
    assert.ok(!seen.has(key), 'loop in ' + phase + ' on ' + read);
    seen.add(key);
    const [, , w, direction, target] = machine[2 * state + bits[head]];
    bits[head] = w;
    head += direction === 'R' ? 1 : -1;
    state = target;
  }
  assert.deepEqual([bits.join(''), head < 0 ? 'L' : 'R', state],
    [write, move, phases.get(next)], phase + ' on ' + read);
}
console.log('All 55 block moves agree.');
