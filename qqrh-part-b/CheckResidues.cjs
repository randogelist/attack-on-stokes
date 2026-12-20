// Static arithmetic checks only. This file does not run Lean.
'use strict'
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
const read = p => fs.readFileSync(path.join(__dirname, p), 'utf8')
const jump = read('QQRH_PartB/Spine/Jump.lean')
const table = BigInt(jump.match(/private def table : ℕ :=\s*(0x[0-9a-fA-F]+)/u)[1])
const label = a => Number((table >> BigInt(5 * a)) & 31n)
const M = 9240
const A = Array.from({length: M}, (_, a) => a).filter(a =>
  [1,7].includes(a % 8) && [3,5,7,11].every(d => a % d !== 0))
const admissible = new Set(A)
const K = [1,2,3,4,5,6]
const step = (a,k) => (2*k*a+1)%M
const expected = new Array(M).fill(0)
let S = admissible
const sizes = [S.size]
for (let i=1; i<=29; i++) {
  S = new Set(A.filter(a => K.some(k => S.has(step(a,k)))))
  if (i <= 28) for (const a of S) expected[a]++
  sizes.push(S.size)
}
assert.deepEqual(sizes, [960,727,636,582,513,444,391,365,343,324,
  313,293,274,258,246,228,204,186,166,147,127,109,90,69,51,38,23,8,4,4])
assert.deepEqual([...S], [3959,6599,7919,9239])
for (let a=0; a<M; a++) assert.equal(label(a),expected[a])
let checked = 0
for (const a of A) for (const k of K) {
  const b = step(a,k)
  if (!admissible.has(b)) continue
  checked++
  assert(label(b) < label(a) || label(a) >= 28)
  if (label(b) >= 28) assert.equal(k,1)
}
assert.equal(checked,855)
console.log('Residue ranks matched in all 9240 slots. Admissible edges checked:',checked)
assert.equal(9239 ** 2 % 18480,1)
assert.equal(9239 % 8,7)
assert.equal(2 * (9239 + 1),18480)
// For x = gamma^2 >= 16, 8x - 1 - 4(4+x) is increasing.
assert(8*16 - 1 >= 4*(4+16))
// All errors below use integer numerators in units of 1/160.
const u = 160
const mass = u/40
const contour = 10*u/32
const full = mass + contour + u/32
const restricted = mass + contour + u/8
const finite = full + u/32
assert.deepEqual([full,restricted,finite],[59,74,64])
assert.equal(2*restricted,148)
assert(Math.max(full,restricted,finite) < u/2)
console.log('Error budgets matched. Full 59/160, restricted 37/80, finite 2/5.')
console.log('Static checks complete. No prime sum evaluated. No Lean check.')
