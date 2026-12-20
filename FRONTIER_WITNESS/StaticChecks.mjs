// Source-level readback only. No compiler, kernel or worker is invoked.
import assert from "node:assert/strict"
import {readFileSync, readdirSync} from "node:fs"
import {fileURLToPath} from "node:url"
import {join, relative, sep} from "node:path"
import {execFileSync} from "node:child_process"

const root = fileURLToPath(new URL(".", import.meta.url))
const read = f => readFileSync(join(root, f), "utf8")
const proj = "FRONTIER_WITNESS"
const sources = new Map(), deps = new Map(), external = new Set()
function walk(dir) {
  for (const e of readdirSync(dir, {withFileTypes:true})) {
    if (e.name.startsWith(".")) continue
    const f = join(dir,e.name)
    if (e.isDirectory()) walk(f)
    if (!e.name.endsWith(".lean")) continue
    const rel = relative(root,f)
    const mod = rel.slice(0,-5).split(sep).join(".")
    assert(!sources.has(mod))
    const source = read(rel)
    sources.set(mod,source)
    const body = source.replace(/\/-[\s\S]*?-\//g, "").replace(/--[^\n]*/g, "")
    assert(!/\b(sorry|admit|native_decide|sorryAx|unsafe)\b|^\s*(?:private\s+)?(?:axiom|opaque)\s/m.test(body),mod)
    const imports = [...body.matchAll(/^import\s+([\w.]+)/gm)].map(m=>m[1])
    deps.set(mod,imports.filter(t=>t.startsWith(proj)))
    for (const t of imports) if (!t.startsWith(proj)) external.add(t)
  }
}
walk(root)
function closure(mod,seen=new Set(),stack=new Set()) {
  assert(sources.has(mod),"missing module "+mod)
  assert(!stack.has(mod),"cycle "+mod)
  if (seen.has(mod)) return seen
  stack.add(mod)
  for(const name of deps.get(mod)) closure(name,seen,stack)
  stack.delete(mod)
  return seen.add(mod)
}
const all = new Set([...closure(proj), ...closure(proj+".Checks")])
assert.equal(all.size, sources.size)
const finite=closure(proj+".Finite"), moving=closure(proj+".Moving")
assert(![...finite].some(x=>/Supply|Moving/.test(x)))
assert(![...moving].some(x=>/PrimesBlock|Finite|PrimesData/.test(x)))
const matrices=closure(proj+".FiniteMatrix")
assert([...matrices].every(x=>finite.has(x)))
assert(![...matrices].some(x=>/PrimesBlock|PrimesCore|Supply|Moving/.test(x)))
for(const name of matrices) {
  for(const [,imp] of sources.get(name).matchAll(/^import\s+([\w.]+)/gm))
    assert(imp.startsWith(proj+".")||imp.startsWith("Mathlib."),"Unexpected matrix dependency "+imp)
}
assert(!external.has("Mathlib.Tactic")&&!external.has("Mathlib"))
assert.deepEqual([...external].filter(t=>!t.startsWith("Mathlib.")).sort(),
  ["PrimeRootDecomposition","PrimeRootSieveReduction"])
const statements = [...sources.values()].join("\n")
const names = [...statements.matchAll(/^theorem (FRONTIER_WITNESS\w*)\b/gm)].map(x=>x[1])
assert.equal(names.length,new Set(names).size)
const expected = ["","_ARITHMETIC","_GRID","_FOURIER","_JET","_SIGMA","_INJECTIVE",
  "_ENERGY","_FINITE","_FINITE_MATRICES","_MOVING","_MOVING_16"].map(s=>proj+s)
assert.deepEqual([...names].sort(),expected.sort())
for (const name of names) {
  assert(new RegExp("^#check (?:FrontierWitness\\.)?"+name+"$","m").test(sources.get(proj+".Checks")),name)
  assert(sources.get(proj+".Checks").split("\n").includes("#print axioms FrontierWitness."+name),name)
}
assert.equal(read("lean-toolchain").trim(),"leanprover/lean4:v4.33.0")
assert.equal(JSON.parse(read("lake-manifest.json")).name,proj)
console.log("Source inspection only. No Lean compilation or kernel result.")
console.log(sources.size+" Lean files, "+statements.trimEnd().split("\n").filter(x=>x.trim()).length+" nonblank lines, "+names.length+" named endpoints.")
console.log("Local imports resolve without cycles. Finite and moving branches are independent.")
console.log("FiniteMatrix reaches "+matrices.size+" local modules and only Mathlib externally. No root or sieve dependency.")
console.log("External import names: "+[...external].filter(t=>t.startsWith("Mathlib.")).length+" Mathlib modules, "+[...external].filter(t=>!t.startsWith("Mathlib.")).sort().join(", ")+".")
console.log("No proof placeholders, new axioms, opaque declarations, unsafe or native_decide tokens detected.")
function run(script) {return execFileSync(process.execPath,[join(root,script)],{encoding:"utf8"})}
console.log(run("CheckNodes.mjs").trim())
const independent=run("IntegerChecks.cjs")
const rows = [...sources.get(proj+".Spine.PrimesData").matchAll(/^\s*\|\s*(?:\d+|_)\s*=>\s*(\d+)\s*$/gm)].map(m=>m[1])
assert.deepEqual(rows,[...independent.matchAll(/p=(\d+) /g)].map(m=>m[1]))
console.log("The second checker agrees on all 16 nodes. "+independent.trim().split("\n").at(-1))
// Confirmation of the integer constants in the determinant comparison.
let mass = 1n, den = 1n, fact = 1n
for (let a=0n; a<16n; a++) {
  for(let j=0n; j<15n-a; ++j) {
    const rate=2n*((a+j+1n)/4n-a/4n)
    mass*=rate===0n ? j+1n : rate
    den*=24n
  }
  if(a>0n) fact*=a
}
assert.equal(mass,12n**4n*768n**16n)
assert.equal(den,24n**120n)
assert(mass*2n**479n>den*2n**96n)
assert(fact===1307674368000n && fact<2n**41n)
assert.equal(2n**479n*16n*2n**41n*4n,2n**526n)
assert(526n<539n && 2n*526n===1052n)
assert(69n*(1024n-1n)*24n > 100n*16384n)
const b=29n, c=20000n
assert(315n*15n*c < 100n*32768n*b)
assert(1000n*c*c < 1003n*(c-b)**2n)
console.log("Integer comparisons agree for the Gram margin, node spacing, pivot product, determinant, cofactor and energy bounds.")
