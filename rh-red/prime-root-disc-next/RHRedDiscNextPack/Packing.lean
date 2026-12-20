import RHRed.Reduce
import PrimeRootPacking.Fusion
import RHRedDiscNextPack.Contract

/-!
Repeat folding on the actual E proof, retaining the data, arithmetic and
criterion interfaces. F freezes the analytic dependency set. G permits the
same contractions across both proofs. Derived from PrimeRootPacking and
RHRed.RadialCheck at 91df45dd. Every new declaration goes through addDecl.
-/

namespace RHRedDiscNext.Packing
open Lean RHRed

private def proofAt (env : Environment) (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.find? n | throwError "Expected theorem {n}"
  return th

private structure Item where
  src : Name
  embed : Bool

private def usesOf (v : Expr) : IO (Array (Name × List Level)) := do
  let used ← IO.mkRef (#[] : Array (Name × List Level))
  v.forEach fun e => do
    if let .const n us := e then used.modify (·.push (n, us))
  return ← used.get

/-- A proof may be embedded only when all uses resolve to the same group
at its own universe parameters. Keep every dependency of fixed declarations
and of the types of retained theorems. The cap bounds kernel work per group. -/
private def plan (env : Environment) (s : Result) (root bound criterion dataName : Name)
    (locked : NameHashSet) :
    CoreM (Array Item) := do
  let mods := env.header.moduleNames.map fun m =>
    [`New, `Lib, `RHNative, `RHCriterion, `RHRed, `RHRedPrimeRoot, `RHRedPrimeRootDisc,
     `RHRedDiscNext, `RHInterchange, `PrimeRootDecomposition, `PrimeSeedAdmissibility,
     `PrimeSeedPrimality, `Mathlib].any (·.isPrefixOf m)
  let mut held := locked
  -- The simplifier can create new calls to these polymorphic lemmas
  -- after the source graph has been scanned. Keep those calls explicit.
  for helper in #[``RHRed.Rewrite.chain, ``RHRed.Rewrite.mapBoth, ``RHRed.Rewrite.mapLeft] do
    held := held.insert helper
  let mut owner : Std.HashMap Name (Name × List Level) := {}
  let mut mixed : NameHashSet := {}
  let mut weight : Std.HashMap Name Nat := {}
  let mut items : Array Item := #[]
  for n in s.order.reverse do
    let row := s.graph[n]!
    let allowed := match env.getModuleIdxFor? n with
      | some idx => mods[idx.toNat]!
      | none => (`RHRedDiscNext).isPrefixOf n
    if held.contains n || !allowed then
      for d in row.deps do held := held.insert d
      continue
    let some (.thmInfo th) := env.find? n |
      for d in row.deps do held := held.insert d
      continue
    if n != root && !owner.contains n then continue
    let mut group := n
    if n != root && n != bound && n != criterion && n != dataName && !mixed.contains n then
      if let some (g, us) := owner[n]? then
        if us == th.levelParams.map Level.param && weight[g]! + row.size ≤ 350000 then
          group := g
    if group == n then
      for d in th.type.getUsedConstants do held := held.insert d
    weight := weight.insert group ((weight[group]?).getD 0 + row.size)
    items := items.push ⟨n, group != n⟩
    for (d, us) in (← usesOf th.value) do
      if held.contains d || mixed.contains d then continue
      if let some (g, vs) := owner[d]? then
        if g != group || vs != us then mixed := mixed.insert d
      else
        owner := owner.insert d (group, us)
  logInfo m!"DiscNext packing {items.size} theorems in {weight.size} groups"
  return items.reverse

/-- Strip metadata and private binder names only inside the new proof
values. Use de Bruijn indices for eta contraction and removal of unused lets.
The optional second pass also contracts beta redexes and used lets. -/
private partial def compact (expand : Bool) (e : Expr) :
    StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .const .. => return e
  | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let v ← e.traverseChildren (compact expand)
    let r := match v with
      | .mdata _ b => b
      | .forallE _ t b bi => Expr.forallE `_ t b bi
      | .lam _ t b bi =>
        match b with
        | .app f (.bvar 0) =>
          if !f.hasLooseBVar 0 then f.lowerLooseBVars 1 1
          else Expr.lam `_ t b bi
        | _ => Expr.lam `_ t b bi
      | .letE _ t a b nd =>
        if b == mkBVar 0 then a
        else if !b.hasLooseBVar 0 then b.lowerLooseBVars 1 1
        else if expand then b.instantiate1 a
        else Expr.letE `_ t a b nd
      | .app (.lam _ _ b _) a => if expand then b.instantiate1 a else v
      | _ => Contract.reduce (PrimeRootPacking.Fusion.fuse v)
    modify fun cache => cache.insert e r
    return r

/-- Count distinct nodes locally, including shared subterms just once.
This is a selection heuristic. Only the complete standalone export gives ERC. -/
private def weight (e : Expr) : IO Nat := do
  let size ← IO.mkRef 0
  e.forEach fun _ => size.modify (· + 1)
  size.get

/-- Compare against the redirected original as well as the two contraction
passes. This local score is used only to choose an expression. -/
private def chooseBody (v : Expr) : IO (Expr × Nat) := do
  let c : Expr := (compact false (Rewrite.shrink {} v)).run' {}
  let e : Expr := (compact true c).run' {}
  if v == c && c == e then return (c, 0)
  let a ← weight v
  let b ← if c == v then pure a else weight c
  let d ← if c == e then pure b else weight e
  if d < b && d < a then return (ShareCommon.shareCommon' e, a - d)
  if b ≤ a then return (c, a - b)
  return (v, 0)

private def build (env : Environment) (items : Array Item) (root dest : Name) :
    CoreM Rewrite.Renames := do
  let mut names : Rewrite.Renames := {}
  let mut embedded : Std.HashMap Name (List Level × Expr) := {}
  let mut saved : Nat := 0
  let mut shortened : Nat := 0
  for item in items do
    let n := item.src
    let th ← proofAt env n
    let (body, delta) ← chooseBody (Rewrite.redirect names th.value)
    if delta > 0 then
      saved := saved + delta
      shortened := shortened + 1
    let value := body.replace fun e => match e with
      | .const d us =>
        match embedded[d]? with
        | some (vs, v) => if us == vs then some v else none
        | none => none
      | _ => none
    if item.embed then
      embedded := embedded.insert n (th.levelParams.map Level.param, value)
      continue
    if n != root && value.equal th.value then continue
    let fresh := if n == root then dest else Name.num (Name.str dest "Part") names.size
    addDecl (.thmDecl { th with name := fresh, value, all := [fresh] })
    names := names.insert n fresh
  unless names[root]? == some dest do throwError "Missing packed proof"
  logInfo m!"DiscNext {shortened} shorter values, {saved} local nodes before embedding"
  logInfo m!"DiscNext embedded {embedded.size} proofs and rebuilt {names.size} theorems"
  return names

private def checkEnd (env : Environment) (s : Result) (root bound criterion : Name)
    (dataType : Expr) : CoreM Name := do
  let t ← proofAt env root
  unless t.type.isConstOf `RiemannHypothesis &&
      t.value == mkApp (mkConst criterion) (mkConst bound) do
    throwError "Expected the closed RH application at {root}"
  let mut hits : Array Name := #[]
  for n in s.order do
    let some ci := env.find? n | throwError "Missing reachable declaration {n}"
    if n != root && ci.type == t.type then throwError "Existing RH input {n} in {root}"
    if ci.type == dataType then hits := hits.push n
  unless hits.size == 1 do throwError "Unexpected data providers {hits}"
  unless s.order.contains `PrimeSeedAdmissibility.IsPrimeRoot do
    throwError "Lost the prime-root predicate in {root}"
  for n in #[`exists_data, `RHRed.RadialCheck.radialRH, `RHRed.RadialCheck.bound,
      `exists_prime_modEq_one_log_mem, `RHRed.Powers.exists_prime_modEq_one_log_mem,
      `RHRedPrimeRoot.fixed_log_root_window, `RHRedPrimeRootDisc.uniform_prime_root_window,
      `RHRedPrimeRootDisc.root_of_mass, `RHRedWeakPNT.psiAP, `RHRedWeakPNT.thetaAP,
      `New.grh, `riemannHypothesis, `RHRed.ThickTransfer.transfer] do
    if s.order.contains n then throwError "Unexpected input {n}"
  let axs ← collectAxioms root
  let expected := #[``propext, ``Classical.choice, ``Quot.sound]
  unless axs.size == expected.size && expected.all (fun a => axs.contains a) do
    throwError "Unexpected axioms {axs} at {root}"
  logInfo m!"DiscNext {root} supplier {hits[0]!}, axioms {axs}"
  return hits[0]!

/-- Rebuild the theorem without assuming its conclusion. Preserve the argument
and result types at the three interfaces even when their proofs are packed. -/
def run (root dest bound criterion provider : Name) (whole : Bool) : CoreM Unit := do
  let env ← getEnv
  let base ← proofAt env root
  let dataType := (← proofAt env provider).type
  let before ← scan env root (← restoredGraph env)
  let d ← checkEnd env before root bound criterion dataType
  let analytic ← scan env criterion before.graph
  let mut locked : NameHashSet := {}
  unless whole do
    for n in analytic.order do locked := locked.insert n
  let items ← plan env before root bound criterion d locked
  let names ← build env items root dest
  let env ← getEnv
  let after ← scan env dest analytic.graph
  let newB := (names[bound]?).getD bound
  let newC := (names[criterion]?).getD criterion
  let newD := (names[d]?).getD d
  let selected ← checkEnd env after dest newB newC dataType
  let finalThm ← proofAt env dest
  unless selected == newD && finalThm.type == base.type do
    throwError "Changed data or conclusion"
  if !whole && newC != criterion then throwError "Changed frozen criterion"
  for (old, fresh) in [(bound, newB), (criterion, newC), (d, newD)] do
    let a ← proofAt env old
    let b ← proofAt env fresh
    unless a.type == b.type do throwError "Changed interface at {fresh}"
  let mut seen : NameHashSet := {}
  for n in after.order do seen := seen.insert n
  for item in items do
    if item.embed && seen.contains item.src then
      throwError "Embedded proof still reachable {item.src}"
  if seen.contains root then throwError "Used the existing RH theorem"
  let delta := Int.ofNat after.nodes - Int.ofNat before.nodes
  logInfo m!"DiscNext {dest} vs E, {before.nodes} to {after.nodes} compound nodes, signed change {delta}"
  logInfo m!"DiscNext {dest} declarations {before.order.size} to {after.order.size}"

end RHRedDiscNext.Packing
