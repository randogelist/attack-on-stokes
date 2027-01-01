/* BitwiseVisits r4. Static source and exact integer checks. No compiler calls. */
import fs from 'node:fs'
import {fileURLToPath} from 'node:url'
import {strict as assert} from 'node:assert'
const root=fileURLToPath(new URL('../', import.meta.url))
const read=path=>fs.readFileSync(root+path,'utf8')
const files=new Map()
function visit(p){
  for(const d of fs.readdirSync(root+p,{withFileTypes:true})){
    const path=p+'/'+d.name
    if(d.isDirectory())visit(path)
    else if(d.name.endsWith('.lean')){
      const s=read(path)
      assert(!/\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by)\b/.test(s),path)
      const name=path.slice(0,-5).replaceAll('/','.')
      assert(!files.has(name),name)
      files.set(name,s)
    }
  }
}
visit('CollatzDeltaOne')
visit('R7Descent')
visit('BitwiseAP')
const base='CollatzDeltaOne.BitwiseVisits.'
const deps=new Map()
for(const [n,s] of files){
  const imports=[...s.matchAll(/^(?:public |private )?import (?:all )?([^\s]+)/gm)].map(m=>m[1])
  for(const x of imports) assert(files.has(x)||/^(Mathlib\b|Level\.(Five|FixedTime)\.|CollatzPosDens\.|CollatzDeltaOne\.Prefix$|IntervalSolution$)/.test(x),n+' -> '+x)
  deps.set(n,imports)
  if(n.startsWith(base)){
    const stack=[], pairs={'(':')','{':'}','[':']','⟨':'⟩'}
    for(const c of s.replace(/\/-[\s\S]*?-\/|--[^\n]*/g,'')){
      if(pairs[c])stack.push(pairs[c])
      else if(')]}⟩'.includes(c))assert.equal(stack.pop(),c,n)
    }
    assert.equal(stack.length,0,n)
  }
}
function graph(n,open=new Set(),done=new Set()){
  assert(!open.has(n),'cycle '+n)
  if(done.has(n))return done
  open.add(n)
  for(const x of deps.get(n)??[])graph(x,open,done)
  open.delete(n)
  done.add(n)
  return done
}
for(const n of deps.keys())graph(n)
const targets=['main','Transfer','Spine.Core','Criterion','Route']
for(const target of targets){
  const g=graph(base+target)
  assert.equal(g.has('IntervalSolution'),target==='main',target)
  const ext=[...g].filter(n=>!files.has(n))
  if(['Spine.Core','Route'].includes(target))assert.deepEqual(ext,['Mathlib'])
  console.log(target, 'local modules',g.size-ext.length, 'external import roots',ext.length)
}
const sources=[...files.keys()]
const countPrefix=prefix=>sources.filter(n=>n.startsWith(prefix)).length
assert.equal(countPrefix('R7Descent.'),142)
assert.equal(countPrefix('BitwiseAP.'),19)
assert.equal(countPrefix(base),19)
assert(graph(base+'Transfer').has('CollatzDeltaOne.Prefix'))
assert(![...graph(base+'main')].some(n=>n.startsWith('R7Descent.')))
assert(files.get(base+'main').includes('theorem main :\n    ∃ δ'))
assert(files.get(base+'main').includes('exact transfer interval_bound'))
console.log('Lean sources',files.size,'including 19 local AP modules')
const get=x=>files.get(base+'Spine.'+x)
const p=get('Payment'),w=get('Window'),l=get('Numbers')
function product(name){
  const m=p.match(new RegExp('def '+name+' : ℕ :=([0-9 *\\n]+)'))
  const a=m[1].trim().split('*').map(x=>BigInt(x.trim()))
  assert.equal(a.length,5)
  return a.reduce((x,y)=>x*y)
}
function quote(s,name){
  let m=s.match(new RegExp('def '+name+' : Ratio := ⟨([0-9]+), 10\\^([0-9]+)⟩'))
  return [BigInt(m[1]),10n**BigInt(m[2])]
}
const T=10n**30n, U=1n<<100n, Q=1n<<72095n
const G=(T-489608371407255350493820620776n)**33n*(1n<<6603n)
const sn=3n**531n*product('arms')*13n*255n*G*product('cProd')**33n*342000000n*product('kProd')**33n*T**5n
const sd=128n*(1n<<55028n)*10n**75n*product('vProd')**33n*1124847074838n*T**198n*product('dProd')
assert(sn*10n**14257n>1174257509181521116282802n*sd)
const mn=sn*257692669035931853157n*(1n<<55n),md=sd*3n*10n**24n
const lambda=693147180559945309417234n
const K=1n<<38053n
for(const [name,exponent,a,b] of [
  ['centerQuote',47237n,4n*mn*10n**24n,md*lambda],
  ['ordinaryQuote',47238n,2n*mn*10n**24n,md*lambda],
  ['fastQuote',47239n,2n*(Q-1n)*mn,(Q+1n)*md]]){
  const [x,y]=quote(l,name)
  assert.equal(a*y/b,x)
  assert(a*y>b*x && x*(1n<<exponent)>y && 3n*y>2n*K*x)
  console.log(name,x.toString(),'strict integer comparisons passed')
}
const [f,d]=quote(w,'fee'),[t,e]=quote(w,'gain'),[x,y]=quote(l,'fastQuote')
assert(e===d && f*md<d*mn && x*e<t*y && t*2n*U<(U-4n)*(t+2n*f))
assert(w.includes(String(t+2n*f)) && w.includes(String(2n*U)) && w.includes(String(U-4n)))
assert(K*K===1n<<76106n && K*K<9n*(1n<<94474n))
assert.equal(8919050788391+8856817112596+8802296336857+8714099328616+8701548692887+8648841320887+8581262808468+8654116398306+8*672787447553,8*9407541545929)
assert.equal(2220+2991+8*2833+6603,34478)
assert.equal(80162+2220+2991+8*2650,72095+34478)
assert(427+8*144+7<1671)
const a=JSON.parse(read('lake-manifest.json')), b=JSON.parse(read('Dependencies.json'))
const direct=read('lakefile.toml').split('[[lean_lib]]')[0].split('[[require]]').slice(1)
const expected=[...b.interval.dependencies,{
  name:b.interval.package,rev:b.interval.revision,url:'https://github.com/'+b.interval.repository+'.git'
}]
assert.equal(a.packages.length,expected.length+2)
assert.equal(direct.length,a.packages.filter(v=>!v.inherited).length)
for(const dep of expected){
  const pkg=a.packages.find(v=>v.name===dep.name)
  assert(pkg && pkg.type==='git' && pkg.rev===dep.rev && pkg.url===dep.url,dep.name)
  assert(pkg.inherited && pkg.rev===pkg.inputRev,dep.name)
}
for(const p of a.packages.filter(v=>!v.inherited)) {
  assert.equal(p.type,'path')
  assert(direct.some(x=>x.includes('name = "'+p.name+'"') && x.includes('path = "'+p.dir+'"')))
}
assert.equal(a.packages.find(v=>v.name===b.mathlib.name).dir,b.mathlib.path)
assert.equal(b.toolchain,'leanprover/lean4:v4.33.0')
assert.equal(read('lean-toolchain').trim(),b.toolchain)
assert(graph(b.target).has(b.interval.module))
const core=b.intermediate
assert.equal(core.target,base+'Transfer')
assert(graph(b.target).has(core.target))
const config=read(core.package+'/lakefile.toml')
const lock=JSON.parse(read(core.package+'/lake-manifest.json'))
assert.equal(read(core.package+'/lean-toolchain').trim(),core.toolchain)
assert.equal(lock.packages.length,1)
const native=lock.packages[0]
assert.equal(native.type,'path')
assert.equal(native.name,core.dependency)
assert.equal(native.dir,'../../../LeanCutout/NativeMathlib/Mathlib433')
assert(config.includes('name = "'+native.name+'"') && config.includes('path = "'+native.dir+'"'))
assert(config.includes('srcDir = ".."') && config.includes('roots = []'))
const globs=JSON.parse(config.split('globs = ')[1].split('[[lean_lib]]')[0])
const modules=[...graph(core.target)].filter(n=>n.startsWith(base))
assert.deepEqual(globs.sort(),modules.sort())
const projectGlobs=s=>JSON.parse(s.split('globs = ').at(-1))
assert.deepEqual(projectGlobs(config),projectGlobs(read('lakefile.toml')))
assert.equal(projectGlobs(config).length,62)
assert(projectGlobs(config).includes('CollatzDeltaOne.Prefix'))
const port=read('Proofs433/lakefile.lean')
const names=[...port.matchAll(/moduleNames "([^"]+)"/g)].flatMap(m=>m[1].split(' '))
assert.equal(names.length,13185)
assert.equal(new Set(names).size,names.length)
assert(names.includes('IntervalSolution') && !names.includes('IntervalChallenge'))
for(const p of expected) assert(port.includes('prepareSource pkg.dir '+String.fromCharCode(96)+p.name))
const tool=read('Proofs433/tools/prepare.sh')
assert(!/\b(?:python3?|sha256sum|openssl)\b/i.test(port+'\n'+tool))
assert.equal(b.revision,4)
assert.equal(core.toolchain,b.toolchain)
const rules=read('Proofs433/tools/conditionals.sed')
const replacements=[...rules.matchAll(/^s\/\\<([a-z_]+)\\>\/([a-z_]+)\/g$/gm)]
assert.equal(replacements.length,8)
for(const name of graph(b.target)) {
  if(!files.has(name)) continue
  for(const [,old] of replacements)
    assert(!new RegExp('\\b'+old+'\\b').test(files.get(name)),name+' uses '+old)
}
const adjust=read('Proofs433/tools/foundation.sh')
const paths=adjust.split("<<'FILES'\n")[1].split('\nFILES\n')[0].split('\n')
assert.equal(paths.length,66)
assert.equal(new Set(paths).size,66)
assert(adjust.includes(expected.find(x=>x.name==='CollatzFoundation').rev))
for(const path of paths) assert(names.includes(path.slice(0,-5).replaceAll('/','.')),path)
assert(tool.includes('tools/foundation.sh') && tool.includes('tools/conditionals.sed'))
assert(port.includes('lean_lib BV433PrefixFree where'))
assert(read('Proofs433/tools/backport.awk').includes('BV433PrefixFree'))
assert(read('Proofs433/tools/BV433PrefixFree.lean').includes('def IsPrefixFree'))
console.log('Lean 4.33 compatibility checks:',paths.length,'Foundation paths and',replacements.length,'conditional rules')
for(const [label,n] of [['PlusD',168],['WideD',120]])
  assert.equal(names.filter(s=>new RegExp('^'+label+'[0-9]{4}$').test(s)).length,n)
console.log('Lean 4.33.0 source pins',expected.length,'registered proof modules',names.length)
console.log('Transfer modules',modules.length,'+ 19 AP + 62 project imports')
console.log('Window rate, inverse-square factor, strip, gate and shared pins passed')
console.log('Static checks only. No Lean elaboration or verification.')
