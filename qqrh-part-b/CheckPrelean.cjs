'use strict'
// Source and scalar checks only. This file never invokes Lean or Lake.
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
const read = p => fs.readFileSync(path.join(__dirname, p),'utf8')
const all = ['CX_this.lean','QQRH_PartB.lean',
  ...fs.readdirSync(path.join(__dirname,'QQRH_PartB'),{recursive:true})
    .filter(p=>p.endsWith('.lean')).map(p=>path.join('QQRH_PartB',p))]
const files = new Map(all.map(p => [p.slice(0,-5).split(path.sep).join('.'),read(p)]))
const imported = new Map()
const ext = new Set()
for (const [moduleName, code] of files) {
  const clean = code.replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'')
  assert(!/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b/u.test(clean),
    'Unexpected placeholder or external declaration in '+moduleName)
  const deps = Array.from(clean.matchAll(/^import\s+([^\s]+)\s*$/gm),m=>m[1])
  imported.set(moduleName,deps)
  for(const name of deps) if(!files.has(name)){
    assert(!name.startsWith('QQRH_PartB') && name !== 'CX_this',name)
    ext.add(name)
  }
}
function walk(name,via,seen){
  if(via.includes(name))throw Error('Cycle at '+name)
  if(seen.has(name)||!files.has(name))return
  for(const dep of imported.get(name))walk(dep,[...via,name],seen)
  seen.add(name)
}
const main = 'QQRH_PartB.main'
const active = new Set()
walk(main,[],active)
for(const dep of ['CX_this','Score','TermProof','Jump','Cap','Factor','LowHeight',
                    'GaussianKernel','BudgetDefinition','BudgetBasis','BudgetHigh','BudgetLow',
                    'BudgetMain','Budget','RawEndpoint','AbelReduction','Variation','Threshold']){
  assert(active.has(dep==='CX_this'?dep:'QQRH_PartB.Spine.'+dep),dep)
}
const prefix = 'QQRH_PartB.Spine.'
for (const name of ['Assembly','Gaussian','EventualMass','ZeroHeight']){
  assert(!active.has(prefix+name), 'Auxiliary route imported by main: '+name)
}
const activeCode = [...active].map(name=>files.get(name)
  .replace(/\/-[\s\S]*?-\//g,'').replace(/--[^\n]*/g,'')).join('\n')
assert(!/\b(?:directRH|fromFixedBound|riemannHypothesis_fromCompactArithmetic|RECORD_SEED_IS_PRIME|XiMass|PrimeGaussian)\b/u.test(activeCode),
  'Unexpected direct reference in the main source')
for(const branch of ['Budget','TermProof','Jump','Factor','AbelReduction','Cap']){
  const deps = new Set()
  walk(prefix+branch,[],deps)
  const direct = new Set([...deps].flatMap(n=>imported.get(n)).filter(n=>!files.has(n)))
  if(['Budget','TermProof','Jump','Factor'].includes(branch)){
    assert([...direct].every(n=>['Mathlib','PrimeRootDecomposition','PrimeRootInfinitude'].includes(n)),branch)
  }
  if(branch==='Cap') assert(!deps.has(prefix+'Score'))
  if(branch==='AbelReduction') assert(!deps.has(prefix+'Cap'))
  console.log(branch+': '+deps.size+' local modules; external imports '+[...direct].sort().join(', '))
}
const allSeen=new Set()
for(const root of ['QQRH_PartB','QQRH_PartB.Work'])walk(root,[],allSeen)
assert.equal(allSeen.size,files.size)
assert.match(files.get(main),/^theorem partB : CX_this score :=\s*partB_of_budget gaussianBudget_proof$/m)
assert.match(files.get(main),/^theorem partB_factor16 : PrimeRootFactor16 score :=\s*factor16_of_eventual termRounding \(eventualRaw_of_budget gaussianBudget_proof\)$/m)
for(const result of ['jump14','jump14Infinite','termRounding','gaussianBudget_proof',
                     'partB_score_tail','partB_factor16','reflectCap','partB']){
  assert(files.get(main).split('\n').includes('#print axioms QQRHPrimeRootArithmetic.PartB.'+result))
}
assert(files.get(main).includes('#print axioms RHRed.Box.cap'))
assert(files.get(main).includes('example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=\n  QQRHPrimeRootArithmetic.PartB.partB'))
assert.equal(read('lean-toolchain').trim(),'leanprover/lean4:v4.33.0')
assert.equal(JSON.parse(read('lake-manifest.json')).name,'QQRHPartBCandidate')
assert.match(files.get('QQRH_PartB.Spine.Budget'),/^theorem gaussianBudget_proof : GaussianBudget := by$/m)
assert.match(files.get('QQRH_PartB.Spine.TermProof'),/^theorem termRounding : TermRounding :=/m)
assert.match(files.get('QQRH_PartB'),/^example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=/m)
console.log(files.size+' local Lean files, '+active.size+' reachable from '+main+', no local import cycles or missing local modules.')
console.log('Outside imports: '+[...ext].sort().join(', '))
console.log('The final declaration has no explicit binders. This textual check does not elaborate terms.')

// Exact integer tests for the finite constants in the Gaussian argument.
const assertNonnegative = n => assert(n>=0n)
// 1/2 + 1/8 = 5/8. The square comparison at t=64 is
// 8(5/8*(1+32d²) - (1/2+|d|)) = (4|d|-1)² + 144d².
assert.equal(5*32,16+144)
assert.equal(2*63,9*2*7)
assert(2*2*2 < 3*3) // √2 < 3/2
assert(5*3 < 2*4*2) // (5/4)(3/2) < 2
assert.equal(2*64-3*16,80)
assert.equal(2*8-3*3,7)
assert.equal(2*2-3,1)
assert(15*8+1 < 4*32)
for (const N of [1024n,1024n**2n,2n*40n**8n,10n**45n]){
  // t≤N/63 and y≤N+1/8. Denominator 1008 clears every fraction.
  const peak=504n*N + 63n + 8n*N
  assertNonnegative(672n*N-126n*N-peak)
  assertNonnegative(882n*N-126n*N-peak)
  assertNonnegative(2n*N*1008n - (1008n*N+126n+32n*N) - 336n*N)
}
for (const A of [1n,7n,10n**17n]) for (const S of [0n,3n,10n**20n]){
  const L=24n**3n*(8n+A*(72n+2n*S))
  for (const N of [L,L+1n,10n*L]){
    const cost=6n+2n*N+A*(64n*N**2n+8n*N+2n*S)
    assertNonnegative(N**3n-24n**3n*cost)
  }
}
console.log('Finite scalar checks passed. No native verification is implied.')
