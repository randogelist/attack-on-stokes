'use strict'
// Text checks and finite integer tests. This script invokes no proof assistant.
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
const read = p => fs.readFileSync(path.join(__dirname, p), 'utf8')
const source = new Map()
const files = ['QQRH_PartA.lean', ...fs.readdirSync(path.join(__dirname,'QQRH_PartA'), {recursive:true})
  .filter(p=>p.endsWith('.lean')).map(p=>path.join('QQRH_PartA',p))]
for (const p of files) {
  const clean = read(p).replace(/\/-[\s\S]*?-\//g, '').replace(/--[^\n]*/g, '')
  assert(!/\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern|run_cmd)\b/.test(clean),p)
  assert(!/^\s*(?:abbrev|def)\s+(?:CX_this|PrimeRootFactor16|RiemannHypothesis|CofinalSlopeQQRH|score|QQRH)\b/m.test(clean),p)
  source.set(p.slice(0,-5).split(path.sep).join('.'),clean)
}
function graph(name, stack = [], seen = new Set()) {
  assert(!stack.includes(name), 'Import cycle at '+name)
  if (seen.has(name)) return seen
  seen.add(name)
  if (!source.has(name)) {
    assert(!name.startsWith('QQRH_PartA.'), 'Missing '+name)
    return seen
  }
  for (const [,dep] of source.get(name).matchAll(/^import\s+(\S+)$/gm)) graph(dep,[...stack,name],seen)
  return seen
}
const main = graph('QQRH_PartA.main')
const combined = graph('QQRH_PartA.Combined')
const arithmetic = graph('QQRH_PartA.Arithmetic')
const deps = g => [...g].filter(k=>!source.has(k)).sort()
assert.deepEqual(deps(main), ['CX_this','QQRH_PartB.Spine.Score','RHMaster.QQRHClosure'])
assert.deepEqual(deps(arithmetic), ['QQRH_PartB.Spine.Factor','RHMaster.QQRHClosure'])
assert(combined.has('QQRH_PartB.main') && combined.has('RHRed.LocalCap'))
assert(!combined.has('QQRH_PartA.Arithmetic') && !arithmetic.has('QQRH_PartA.main'))
assert([...source.keys()].every(k=>graph('QQRH_PartA').has(k)||combined.has(k)||arithmetic.has(k)))
const a = source.get('QQRH_PartA.main')
const unified = source.get('QQRH_PartA.Combined')
assert(unified.includes('⟨partA, PartB.partB, cofinal_of_project_cap, partAB⟩'))
const partB = read('../qqrh-part-b/QQRH_PartB/main.lean')
const partAName = 'QQRHPrimeRootArithmetic.PartA.'
const names = (text, prefix) => text.split('\n').filter(l=>l.startsWith(prefix)).map(l=>l.slice(prefix.length).trim())
for (const [prefix, additional, count] of [
  ['#check ', ['after_partB','partAB','unified'], 7],
  ['#print axioms ', ['allSlopes_of_project_cap','cofinal_of_project_cap','after_partB','partAB','unified'], 24]
]) {
  const expected = new Set([...names(a,prefix), ...names(partB,prefix),
    ...additional.map(d=>partAName+d)])
  const actual = names(unified,prefix)
  assert.equal(actual.length,count,prefix)
  assert.deepEqual(new Set(actual),expected,prefix)
  assert.equal(expected.size,count,prefix)
}
console.log('Combined covers 7 type checks and 24 distinct axiom reports.')
assert(a.includes('CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :='))
assert(a.includes('CX_this PartB.score → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) :='))
assert(a.includes('fun _ => rh_of_cofinal'))
assert(source.get('QQRH_PartA.Spine.Cofinal').includes('RHMaster.rh_iff_cofinalSlopeQQRH.mpr'))
assert(source.get('QQRH_PartA.Arithmetic').includes('cofinal_of_quartic (K := PartB.score) h.2'))
assert(!/\.mp\b|rh_of_CX_this|\.1\.2\.2|reflectCap|directRH/.test(source.get('QQRH_PartA.Arithmetic')))
assert(!/rh_iff_cofinalSlopeQQRH|allSlopeQQRH_of_rh|reflectCap|directRH/.test(source.get('QQRH_PartA.Spine.CapWedge')))
assert.equal(read('lean-toolchain').trim(),'leanprover/lean4:v4.33.0')
const lock = JSON.parse(read('lake-manifest.json'))
assert.equal(lock.name, 'QQRHPartA')
assert.equal(lock.packages.length,10)
assert(lock.packages.every(p=>p.type==='path'))
assert.deepEqual(lock.packages.filter(p=>!p.inherited).map(p=>p.name),['QQRHPartBCandidate'])
const roots = [...read('lakefile.toml').matchAll(/^  "([^"]+)",$/gm)].map(m=>m[1])
assert.equal(roots.length,18)
assert.equal(new Set(roots).size,18)
assert(roots.includes('RHMaster.QQRHClosure') && !roots.includes('AngularMaster.ZeroGeometry'))
let edges=0, slopes=0
for(let p=0n;p<=1024n;p++) for(const extra of [0n,1n,2n,19n,1024n]) {
  const q = 2n*p+1n+extra
  assert(q**4n-16n*p**4n>=q**3n)
  edges++
}
for(let b=0n;b<=12n;b++) for(let s=1n;s<=14n;s++)
  for(let d=-5n;d<=5n;d++) for(let y=-12n;y<=12n;y++) {
    // B = b/48. The sum of the two slacks is the wedge comparison.
    const a = b*(y*y-d*d)-48n*d*d, c = 48n-(s*s-1n)*b
    assert.equal(s*s*a+c*y*y,(48n+b)*(y*y-s*s*d*d))
    if (a>=0n && c>=0n) assert(y*y>=s*s*d*d)
    slopes++
  }
console.log(source.size+' Lean files, '+edges+' edge tests, '+slopes+' slope tests. Static checks passed.')
