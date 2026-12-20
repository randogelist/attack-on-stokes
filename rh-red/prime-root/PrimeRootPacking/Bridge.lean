import RHRed.Reduce

/-!
Project structures can contain a proof in the type of a field. In particular
the grid gap enters Data.IsFitFamily and the cyclic norm proof reaches Data
itself. Visit constructor dependencies before changing the structure. Use
ordinary inductive declarations so Lean generates the constructors and
recursors again, checking the same parameter and field types after renaming.
-/
namespace PrimeRootPacking.Bridge
open Lean RHRed

/-- Only simple, nonrecursive project structures are candidates. -/
private def supported (env : Environment) (d : InductiveVal) : Bool := Id.run do
  if d.isUnsafe || d.isRec || d.numNested != 0 || d.all != [d.name] ||
      d.ctors.length != 1 then return false
  let some i := env.getModuleIdxFor? d.name | return (`RHRedPrimeRoot).isPrefixOf d.name
  let m := env.header.moduleNames[i.toNat]!
  return (`New).isPrefixOf m || (`Lib).isPrefixOf m || (`RHNative).isPrefixOf m ||
    (`RHRedPrimeRoot).isPrefixOf m

/-- The kernel stores constructor types separately. A type may be used
even if its constructor never occurs as a constant in the proof. -/
def addFields (references : Expr → Array Name) (env : Environment) (ci : ConstantInfo) (entry : Entry) : Entry := Id.run do
  let .inductInfo d := ci | return entry
  unless supported env d do return entry
  let mut deps := entry.deps
  for c in d.ctors do
    let some (.ctorInfo ctor) := env.find? c | continue
    for n in references ctor.type do
      if n != d.name && !deps.contains n then deps := deps.push n
  return { entry with deps }

/-- Only records already reconstructed during preparation are movable in
the packing phase. Their constructor and recursor must follow the record. -/
def movable (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let owner := match ci with
    | .inductInfo d => d.name
    | .ctorInfo c => c.induct
    | .recInfo r => r.all.headD Name.anonymous
    | _ => Name.anonymous
  unless (`RHRedPrimeRoot.Stage).isPrefixOf owner do return false
  let some (.inductInfo d) := env.find? owner | return false
  return supported env d

/-- Projections store their owner directly, outside the constant nodes. -/
partial def redirect (names : Rewrite.Renames) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (names[n]?).map fun r => mkConst r us
    | .proj n i x => (names[n]?).map fun r => Expr.proj r i (redirect names x)
    | _ => none

def rebuild (env : Environment) (names : Rewrite.Renames) (d : InductiveVal)
    (fresh : Name) : CoreM Rewrite.Renames := do
  unless supported env d do throwError "Cannot rebuild inductive {d.name}"
  let [c] := d.ctors | throwError "Expected one constructor for {d.name}"
  let some (.ctorInfo ctor) := env.find? c | throwError "Missing constructor {c}"
  let moved := names.insert d.name fresh
  let newCtor := Name.str fresh "mk"
  let field : Constructor := { name := newCtor, type := redirect moved ctor.type }
  let ind : InductiveType := { name := fresh, type := redirect names d.type, ctors := [field] }
  addDecl (.inductDecl d.levelParams d.numParams [ind] false)
  return (moved.insert c newCtor).insert (mkRecName d.name) (mkRecName fresh)

end PrimeRootPacking.Bridge
