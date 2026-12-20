// Static arithmetic readback of the finite proof data. No Lean process.
import {readFileSync} from "node:fs"
import assert from "node:assert/strict"

const read = name => readFileSync(new URL("./FRONTIER_WITNESS/Spine/" + name + ".lean", import.meta.url), "utf8")
const rows = [...read("PrimesData").matchAll(/^\s*\|\s*(\d+|_)\s*=>\s*(\d+)\s*$/gm)]
assert.equal(rows.length, 16)
const cases = [...read("Primes").matchAll(/· exact node(\d+)\b/g)].map(m=>m[1])
assert.deepEqual(cases,Array.from({length:16},(_,i)=>String(i).padStart(2,"0")))
const chunks = [...read("PrimesCore").matchAll(/\(b(\d+) : scan p 6 (\d+) = true\)/g)]
assert.equal(chunks.length,8)
for(const [i,[,index,offset]] of chunks.entries()) {
  assert.equal(+index,i)
  assert.equal(+offset,i*64)
}
const q = 18480n ** 2n
const leaf = (a, e, m) => {
  let r = 1n
  while (e > 0n) {
    if (e & 1n) r = r * a % m
    e /= 2n
    a = a * a % m
  }
  return r
}
function smallPrime(p) {
  assert(p >= 2n && p < 7000000n)
  for (let d = 2n; d*d <= p; ++d) assert.notEqual(p % d, 0n)
}
let scans = 0, pairs = 0, count = 0
for (let b = 0; b < 4; ++b) {
  const block = read("PrimesBlock" + b)
  const data = [...block.matchAll(/theorem node(\d+) : Verified (\d+) := by\s+refine verify (\d+) (\d+) (\d+) (\d+)\s+\[([^\]]+)\]/g)]
  assert.equal(data.length, 4)
  for (const [, id, target, pText, aText, tText, uText, fs] of data) {
    const j = count++
    assert.equal(+id, j)
    assert.equal(id,cases[j])
    assert.equal(rows[j][1], j === 15 ? "_" : String(j))
    assert.equal(target, rows[j][2])
    assert.equal(pText, target)
    const p = BigInt(pText), a = BigInt(aText), t = BigInt(tText), u = BigInt(uText)
    assert(p > 2n && p < 2n**52n && p%q === 1n)
    assert(block.includes("theorem sweep" + id + " : scan " + p + " 9 0 = true"))
    assert(block.includes("(by decide +kernel) sweep" + id))
    assert.equal(leaf(a,p-1n,p), 1n)
    let prod = 1n
    for (const [, dText, eText] of fs.matchAll(/\((\d+),\s*(\d+)\)/g)) {
      const d = BigInt(dText), e = BigInt(eText)
      smallPrime(d)
      assert(e > 0n && (p-1n)%d === 0n)
      prod *= d**e
      assert.notEqual(leaf(a,(p-1n)/d,p), 1n)
      ++pairs
    }
    assert.equal(prod, p-1n)
    assert.equal(2n**t * u,p-1n)
    assert(u>0n && u%2n===1n && u<2n**52n)
    assert.notEqual(leaf(2n,u,p),1n)
    for (let k=1n;k<=512n;++k) {
      assert.notEqual(leaf(2n,p,2n*p*k+1n),1n)
      ++scans
    }
    const grid = 2n**(800n + BigInt(j))
    assert(grid < p**16n && 2048n * p**16n <= 2049n * grid)
  }
}
assert.equal(count,16)
assert.equal(scans,8192)
console.log("Exact source-data check passed | " + count + " Lucas certificates | " + pairs +
  " prime-factor tests | 16 root exclusions | " + scans + " successor exclusions | 16 grid cells")
