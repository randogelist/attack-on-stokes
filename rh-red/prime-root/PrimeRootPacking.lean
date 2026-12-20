import RHRed.Reduce
import PrimeRootPacking.Bridge
import PrimeRootPacking.Extra
import PrimeRootPacking.Contract

/-!
Pack a closed proof after replacing selected lemmas by proofs of the same
statements. The caller-first planning rule is adapted from RHRed.CandidateFold.
Here both halves are planned together, starting with the original PrimeRoot
proof. A single kernel pass combines proof folding and equality simplification.
-/

namespace PrimeRootPacking
open Lean RHRed

/-- Accumulate exactly the compound-node and dependency statistics of
`RHRed.inspectDecl`. The two roots share a visited set. Neither wrapping them
in an application nor visiting the same subterm twice is necessary. -/
private structure Summary where
  seen : Std.HashSet Expr := {}
  deps : Std.HashSet Name := {}
  size : Nat := 0
  deriving Inhabited

/-- Preorder and child order matter because the planner assigns group names
using the resulting postorder. A Lean expression cannot contain itself, so
we can mark on entry and use a single lookup per node. -/
private partial def gather (e : Expr) (s : Summary) : Summary :=
  let ⟨seen, deps, size⟩ := s
  let (found, seen) := seen.containsThenInsert e
  if found then ⟨seen, deps, size⟩ else
    match e with
    | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      gather a (gather f ⟨seen, deps, size + 1⟩)
    | .letE _ t v b _ =>
      gather b (gather v (gather t ⟨seen, deps, size + 1⟩))
    | .const n _ => ⟨seen, deps.insert n, size⟩
    | .proj n _ b => gather b ⟨seen, deps.insert n, size + 1⟩
    | .mdata _ b => gather b ⟨seen, deps, size⟩
    | _ => ⟨seen, deps, size⟩

private def summarize (ci : ConstantInfo) : RHRed.Entry :=
  let s := gather ci.type {}
  let t := match ci.value? (allowOpaque := true) with
    | some v => gather v s
    | none => s
  ⟨t.size, t.deps.toArray⟩

/-- Measure a root with the same traversal used for packing and receiver
comparisons. Reuse entries only from the same environment or its ancestors. -/
def scanClosure (env : Environment) (root : Name) (cache : RHRed.Graph) : IO RHRed.Result := do
  let mut graph := cache
  let mut reached : NameHashSet := {}
  let mut count := 0
  let mut order := #[]
  let mut todo := #[(root, false)]
  while !todo.isEmpty do
    let (n, done) := todo.back!
    todo := todo.pop
    if done then
      order := order.push n
      continue
    if reached.contains n then continue
    reached := reached.insert n
    let mut row := graph[n]?
    if row.isNone then
      let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
      let entry := Bridge.addFields (fun e => (gather e {}).deps.toArray) env ci (summarize ci)
      graph := graph.insert n entry
      row := some entry
    let entry := row.get!
    count := count + entry.size
    todo := todo.push (n, true)
    for d in entry.deps do
      if !reached.contains d then todo := todo.push (d, false)
  return ⟨graph, count, order⟩

private def proofAt (env : Environment) (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.find? n | throwError "Expected theorem {n}"
  return th

/-- Check each exchange at its original type. For scheduling, give the old
lemma a single edge to its new proof. This visits replacements themselves
in dependency order, so the gap change also reaches the two new grid proofs.
The resulting declarations still have ordinary kernel-checked bodies. -/
private def stage (env : Environment) (s : Result) (root : Name)
    (changes : Array (Name × Name)) : CoreM (Name × Rewrite.Renames) := do
  let mut swaps : Rewrite.Renames := {}
  let mut graph := s.graph
  for (src, dest) in changes do
    unless s.order.contains src do throwError "Missing input {src}"
    let th ← proofAt env src
    let fresh := Name.num `RHRedPrimeRoot.InputCheck swaps.size
    let value := mkConst dest (th.levelParams.map Level.param)
    addDecl (.thmDecl { th with name := fresh, value, all := [fresh] })
    swaps := swaps.insert src dest
    graph := graph.insert src ⟨0, #[dest]⟩
  let work ← scanClosure env root graph
  let mut names : Rewrite.Renames := {}
  let mut structures : Nat := 0
  for n in work.order do
    if let some dest := swaps[n]? then
      names := names.insert n ((names[dest]?).getD dest)
      continue
    if names.contains n || !work.graph[n]!.deps.any (fun d => names.contains d) then continue
    let fresh := Name.num `RHRedPrimeRoot.Stage names.size
    match env.find? n with
    | some (.thmInfo th) =>
      let type := Bridge.redirect names th.type
      let value := Bridge.redirect names th.value
      if type == th.type && value == th.value then continue
      addDecl (.thmDecl { th with name := fresh, type, value, all := [fresh] })
    | some (.defnInfo d) =>
      let type := Bridge.redirect names d.type
      let value := Bridge.redirect names d.value
      if type == d.type && value == d.value then continue
      addDecl (.defnDecl { d with name := fresh, type, value, all := [fresh] })
    | some (.inductInfo d) =>
      names ← Bridge.rebuild env names d fresh
      structures := structures + 1
      continue
    | _ => throwError "Unsupported caller of a PrimeRoot replacement: {n}"
    names := names.insert n fresh
  let some staged := names[root]? | throwError "No change reached {root}"
  logInfo m!"PrimeRoot redirected {names.size} names across {structures} structures"
  return (staged, names)

private structure Item where
  src : Name
  embed : Bool

private def usesOf (v : Expr) (size : Nat) : IO (Array (Name × List Level)) := do
  let used ← IO.mkRef (#[] : Array (Name × List Level))
  let record (e : Expr) : IO Unit := do
    if let .const n us := e then used.modify (·.push (n, us))
  -- For large terms only the constants need structural deduplication.
  -- Small terms avoid allocating the fixed traversal cache.
  if size < 512 then v.forEach record
  else v.forEachWhere Expr.isConst record
  return ← used.get

/-- Choose how far the final proof pass can propagate past the checked
substitutions. Each scope retains the same prepared arithmetic proof. -/
inductive PackingScope where
  | proofs
  | grid
  | full
  deriving BEq

/-- A proof may be embedded only when all uses resolve to the same group
with a single vector of universe arguments. An untouched input (held) needs
its original dependencies. A type or a definition being rebuilt needs only
a named dependency (mixed), whose proof can still be reduced. The group
size cap limits the cost of checking each combined theorem. -/
private def plan (env : Environment) (s : Result) (root window : Name) (scope : PackingScope) :
    CoreM (Array Item) := do
  let full := scope == .full
  let fixed := scope == .proofs
  let mods := env.header.moduleNames.map fun m =>
    [`New, `Lib, `RHNative, `RHCriterion, `RHInterchange, `RHRed, `RHRedPrimeRoot, `Mathlib].any (·.isPrefixOf m)
  let allowed (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some idx => mods[idx.toNat]!
    | none => (`RHRedPrimeRoot).isPrefixOf n
  let mut held : NameHashSet := {}
  held := (held.insert window).insert `RiemannHypothesis
  let mut owner : Std.HashMap Name (Name × List Level) := {}
  let mut mixed : NameHashSet := {}
  let mut weight : Std.HashMap Name Nat := {}
  let mut items : Array Item := #[]
  let mut specialized : Nat := 0
  let mut definitions : Nat := 0
  let mut records : Nat := 0
  for n in s.order.reverse do
    let row := s.graph[n]!
    if held.contains n || !allowed n then
      for d in row.deps do held := held.insert d
      continue
    -- Reuse the checked record boundary established in Prepared. A
    -- constructor or recursor is regenerated along with its parent.
    let some ci := env.find? n | throwError "Missing packing input {n}"
    if !fixed && Bridge.movable env ci then
      for dep in row.deps do mixed := mixed.insert dep
      if let .inductInfo _ := ci then
        items := items.push ⟨n, false⟩
        records := records + 1
      continue
    -- Retain the definition's complete body. Redirect names only when
    -- all its users can be rebuilt. Leave mutual and unsafe blocks fixed.
    -- Only follow the grid and the declarations already touched by the
    -- checked exchanges, unless the caller requests the library-wide pass.
    -- For each untouched definition the fallback below holds its dependencies.
    if let some (.defnInfo d) := env.find? n then
      if !fixed && (full || (`RHRedPrimeRoot.Stage).isPrefixOf n || (`Data).isPrefixOf n) &&
          (match d.safety with | .safe => true | _ => false) && d.all == [n] &&
          !row.deps.contains n then
        for dep in row.deps do mixed := mixed.insert dep
        items := items.push ⟨n, false⟩
        definitions := definitions + 1
        continue
    let some (.thmInfo th) := env.find? n |
      for d in row.deps do held := held.insert d
      continue
    if n != root && !owner.contains n && !mixed.contains n then continue
    let mut group := n
    if n != root && !mixed.contains n then
      if let some (g, us) := owner[n]? then
        -- Specializing a large body can duplicate its shared subexpressions.
        let small := full || (!fixed && row.size ≤ 1024) || us == th.levelParams.map Level.param
        if small && us.length == th.levelParams.length && weight[g]! + row.size ≤ 350000 then
          group := g
          if us != th.levelParams.map Level.param then specialized := specialized + 1
    if group == n then
      -- In proof-only mode, preserve every theorem statement verbatim.
      for d in th.type.getUsedConstants do
        if fixed then held := held.insert d else mixed := mixed.insert d
    weight := weight.insert group ((weight[group]?).getD 0 + row.size)
    items := items.push ⟨n, group != n⟩
    -- If no dependency can change owner, there is no need to reopen the proof.
    if row.deps.all (fun d => held.contains d || mixed.contains d) then continue
    for (d, us) in (← usesOf th.value row.size) do
      if held.contains d || mixed.contains d then continue
      if let some (g, vs) := owner[d]? then
        if g != group || vs != us then mixed := mixed.insert d
      else
        owner := owner.insert d (group, us)
  logInfo m!"PrimeRoot packing {items.size - definitions - records} theorems in {weight.size} groups, {specialized} specialized, {definitions} definitions and {records} records eligible"
  return items.reverse

/-- Keep substitutions small even before comparing the two DAGs. A value
with loose variables must be shifted at every intervening binder. Let large
telescopes keep their sharing instead of materializing all of those shifts. -/
private def canInline (v body : Expr) : Bool :=
  body.approxDepth ≤ 64 && (v.approxDepth ≤ 8 || !v.hasLooseBVars)

/-- Strip metadata and private binder names only inside the new proof
values. Use de Bruijn indices for eta contraction and removal of unused lets.
The optional second pass also contracts beta redexes and used lets. -/
private partial def compact (extra expand : Bool) (e : Expr) :
    StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .const .. => return e
  | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let v ← e.traverseChildren (compact extra expand)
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
        else if expand && canInline a b then b.instantiate1 a
        else Expr.letE `_ t a b nd
      | .app (.lam _ _ b _) a =>
        if expand && canInline a b then b.instantiate1 a else v
      | _ => if extra then Contract.reduce (Fusion.fuse (Extra.reduce v)) else Fusion.fuse v
    modify fun cache => cache.insert e r
    return r

/-- Count distinct nodes locally, including shared subterms just once.
This is a selection heuristic. Only the complete standalone export gives ERC. -/
private def weightUpTo (limit : Nat) (e : Expr) : IO Nat := do
  let size ← IO.mkRef 0
  e.forEach' fun _ => do
    let n ← size.get
    if n >= limit then return false
    size.set (n + 1)
    return decide (n + 1 < limit)
  size.get

/-- Inline only when the smaller telescope actually pays for any duplication
under binders. Make this choice before inserting already packed dependencies,
so a large closed proof is never beta-expanded at all its call sites. -/
private def chooseBody (v : Expr) (limit : Nat) (extra : Bool) : IO (Expr × Nat) := do
  let base : Expr := (compact extra false v).run' {}
  -- Try the bounded contractions on tactic-generated proofs as well. A
  -- shallow redex in a large proof obeys the same per-substitution bound.
  let a ← weightUpTo (limit + 1) base
  if a > limit then return (base, 0)
  let alt : Expr := (compact extra true base).run' {}
  if base == alt then return (base, 0)
  let b ← weightUpTo a alt
  if b < a then return (ShareCommon.shareCommon' alt, a - b)
  return (base, 0)

/-- Wait for Lean's ordered kernel checks and require a checked theorem for
every submitted name, including declarations outside the final dependency
closure. Read the actual checked values while they are still warm. Only the
final traversal from the root decides which entries contribute to the count. -/
private def finishBatch (env : Environment) (batch : Array Name) (cache : RHRed.Graph) :
    CoreM RHRed.Graph := do
  if batch.isEmpty then return cache
  let checked := env.toKernelEnv
  let mut graph := cache
  for n in batch do
    match checked.find? n with
    | some (.thmInfo th) => graph := graph.insert n (summarize (.thmInfo th))
    | _ => throwError "Unchecked packed theorem {n}"
  return graph

/-- Keep de Bruijn indices and binder annotations. Strip the binder names
of internal theorem types just as compact does for their proof terms. -/
private partial def anonymizeType (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .const .. | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => return e
  | _ =>
    if let some r := (← get)[e]? then return r
    let v ← e.traverseChildren anonymizeType
    let r := match v with
      | .forallE _ t b bi => Expr.forallE `_ t b bi
      | .lam _ t b bi => Expr.lam `_ t b bi
      | .letE _ t a b nd => Expr.letE `_ t a b nd
      | _ => v
    modify fun cache => cache.insert e r
    return r

/-- Rename formal universes by position on the final declaration. The
substitution is simultaneous in both type and value. Callers still supply
exactly the same universe arguments in the same order. No proof is unfolded.
Using Lean's default sequence lets common subexpressions coincide even when
their original source files used different universe names. -/
private def canonicalPart (th : TheoremVal) : TheoremVal :=
  let type := (anonymizeType th.type).run' {}
  let params := (List.range th.levelParams.length).map fun i => Name.str .anonymous s!"u_{i+1}"
  if params == th.levelParams then { th with type }
  else
    let us := params.map Level.param
    { th with
      levelParams := params
      type := type.instantiateLevelParams th.levelParams us
      value := th.value.instantiateLevelParams th.levelParams us }

/-- Finish projection renaming in the same pass that embeds the closed
proof bodies. The first simplification pass has already renamed constants.
A stored proof has already been processed at its own formal universes. -/
private partial def substitute (names : Rewrite.Renames)
    (embedded : Std.HashMap Name (List Name × Expr)) (body : Expr) : Expr :=
  body.replace fun e => match e with
    | .const d us => do
      let (params, proof) ← embedded[d]?
      if us == params.map Level.param then return proof
      return proof.instantiateLevelParams params us
    | .proj n i x => (names[n]?).map fun r => Expr.proj r i (substitute names embedded x)
    | _ => none

private def build (env : Environment) (items : Array Item) (root dest : Name)
    (cache : RHRed.Graph) (scope : PackingScope) : CoreM RHRed.Graph := do
  let limit : Nat := match scope with
    | .proofs => 8192
    | .grid => 16384
    | .full => 350000
  let mut names : Rewrite.Renames := {}
  let mut embedded : Std.HashMap Name (List Name × Expr) := {}
  -- Keys include universe parameters in declaration order. A representative
  -- has already been processed, so no reference can point to a later group.
  let mut first : Std.HashMap (List Name × Expr) Name := {}
  let mut shared := 0
  let mut saved := 0
  let mut shortened := 0
  let mut processed := 0
  let mut copied : Nat := 0
  let mut records : Nat := 0
  let mut renamedLevels : Nat := 0
  let mut graph := cache
  let mut pending : Array Name := #[]
  let mut pendingEnv := env
  let mut batch : Array Name := #[]
  let mut prepareMs := 0
  let mut submitMs := 0
  for item in items do
    if processed % 1024 == 0 then
      IO.println s!"PrimeRoot packing {processed}/{items.size}"
    processed := processed + 1
    let n := item.src
    if let some (.inductInfo d) := env.find? n then
      if cache[n]!.deps.any (fun dep => names.contains dep) then
        let fresh := Name.num `RHRedPrimeRoot.Record records
        names ← Bridge.rebuild env names d fresh
        records := records + 1
      continue
    if let some (.defnInfo d) := env.find? n then
      if cache[n]!.deps.any (fun dep => names.contains dep) then
        let type := Bridge.redirect names d.type
        let value := Bridge.redirect names d.value
        if type != d.type || value != d.value then
          let fresh := Name.num `RHRedPrimeRoot.Definition copied
          addDecl (.defnDecl { d with name := fresh, type, value, all := [fresh] })
          names := names.insert n fresh
          copied := copied + 1
      continue
    let th ← proofAt env n
    let type := Bridge.redirect names th.type
    let key := (th.levelParams, type)
    if n != root && !th.type.isConstOf `RiemannHypothesis then
      if let some prev := first[key]? then
        if let some packed := embedded[prev]? then
          if item.embed then
            embedded := embedded.insert n packed
            shared := shared + 1
            continue
        else
          -- Redirect to the checked representative at the caller's levels.
          names := names.insert n ((names[prev]?).getD prev)
          shared := shared + 1
          continue
      first := first.insert key n
    let t₀ ← IO.monoMsNow
    let (body, delta) ← chooseBody (Rewrite.shrink names th.value) limit (scope != .proofs)
    if delta > 0 then
      saved := saved + delta
      shortened := shortened + 1
    let value := substitute names embedded body
    prepareMs := prepareMs + ((← IO.monoMsNow) - t₀)
    if item.embed then
      embedded := embedded.insert n (th.levelParams, value)
      continue
    if n != root && type == th.type && value.equal th.value then continue
    let fresh := if n == root then dest else Name.num `RHRedPrimeRoot.Part names.size
    let tPart := (← IO.monoMsNow)
    let output : TheoremVal := { th with name := fresh, type, value, all := [fresh] }
    let output := if n == root || scope == .proofs then output else canonicalPart output
    if output.levelParams != th.levelParams then renamedLevels := renamedLevels + 1
    prepareMs := prepareMs + ((← IO.monoMsNow) - tPart)
    -- Only schedule the actual kernel checks asynchronously. Preparing the
    -- next proof uses the immutable input environment and the same renames.
    let t₁ ← IO.monoMsNow
    withOptions (Elab.async.set · true) do
      addDecl (.thmDecl output)
    batch := batch.push fresh
    if batch.size >= 8 || n == root then
      -- Up to two batches can be in flight. Inspect the first while the
      -- kernel works on the second, then retire its environment snapshot.
      graph ← finishBatch pendingEnv pending graph
      pendingEnv ← getEnv
      pending := batch
      batch := #[]
    submitMs := submitMs + ((← IO.monoMsNow) - t₁)
    names := names.insert n fresh
  let draining ← IO.monoMsNow
  graph ← finishBatch pendingEnv pending graph
  graph ← finishBatch (← getEnv) batch graph
  submitMs := submitMs + ((← IO.monoMsNow) - draining)
  logInfo m!"PrimeRoot pipeline prepareMs={prepareMs} submitAndWaitMs={submitMs}"
  unless names[root]? == some dest do throwError "Missing packed proof"
  logInfo m!"PrimeRoot reused {shared} earlier proofs at identical types and universe parameters"
  logInfo m!"PrimeRoot normalized universe parameters of {renamedLevels} packed groups"
  logInfo m!"PrimeRoot beta/zeta shortened {shortened} proofs by {saved} local nodes"
  logInfo m!"PrimeRoot embedded {embedded.size} proofs and redirected {names.size - copied - 3 * records} theorems, {copied} definitions and {records} structures"
  return graph

/-- Keep the original allowlist check and reuse each result for set equality. -/
private def checkedAxioms (root : Name) : CoreM (Array Name) := do
  let axs ← collectAxioms root
  for ax in axs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in {root}"
  logInfo m!"{root} axioms {axs}"
  return axs

/-- Compare two receivers at the identical arithmetic proof before doing
any of the joint exchanges. Count a shared dependency only once. -/
private def receiverDelta (env : Environment) (before : Result)
    (provider original candidate : Name) : CoreM Bool := do
  unless before.order.contains provider && before.order.contains original do
    throwError "Missing fixed-bound input or original receiver"
  unless (← proofAt env original).type == (← proofAt env candidate).type do
    throwError "Receiver type changed"
  let bound ← scanClosure env provider before.graph
  let old ← scanClosure env original before.graph
  let alt ← scanClosure env candidate before.graph
  let mut shared : NameHashSet := {}
  for n in bound.order do shared := shared.insert n
  let extra (r : Result) := r.order.foldl (fun acc n =>
    if shared.contains n then acc else acc + r.graph[n]!.size) (0 : Nat)
  let a := extra old
  let b := extra alt
  unless !alt.order.contains original && !alt.order.contains provider do
    throwError "Receiver depends on the control or the supplier"
  logInfo m!"PrimeRoot receiver standalone {old.nodes} → {alt.nodes}, beyond fixedBound {a} → {b}, arithmetic {bound.nodes}"
  return decide (b < a)

/-- Only the decision and baseline sizes cross the module boundary.
The checked declarations themselves are read from the imported environment.
The first process can release its rewriting tables and temporary terms before
the second process starts packing. -/
private structure Selection where
  root : Name
  staged : Name
  removed : Array Name
  nodes : Nat
  count : Nat
  stagedNodes : Nat

private initialize selections : SimplePersistentEnvExtension Selection (Array Selection) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun xs x => xs.push x
    addImportedFn := fun arrays => arrays.flatten
  }

/-- Rebuild the affected callers, verify the substitutions and save the
selected root for the downstream module. -/
def prepare (root : Name) (changes : Array (Name × Name))
    (receiver : Option (Name × Name × Name) := none) : CoreM Unit := do
  let env ← getEnv
  let started ← IO.monoMsNow
  let original ← proofAt env root
  unless original.type.isConstOf `RiemannHypothesis do throwError "Original RH type changed"
  let a ← checkedAxioms root
  let axiomsDone ← IO.monoMsNow
  let before ← scanClosure env root {}
  IO.println s!"PrimeRoot scanned {before.order.size} declarations"
  let mut selected := changes
  if let some (provider, source, candidate) := receiver then
    if ← receiverDelta env before provider source candidate then
      selected := selected.push (source, candidate)
      logInfo m!"PrimeRoot receiver selected {candidate}"
    else
      logInfo m!"PrimeRoot receiver retained {source}"
  let scanned ← IO.monoMsNow
  let (staged, renamed) ← stage env before root selected
  let env ← getEnv
  let stagedAt ← IO.monoMsNow
  let mid ← scanClosure env staged before.graph
  for (src, replacement) in selected do
    let current := (renamed[replacement]?).getD replacement
    unless mid.order.contains current && !mid.order.contains src do
      throwError "Exchange failed for {src}"
  let prepared ← proofAt env staged
  unless prepared.type == original.type do throwError "Changed staged conclusion"
  let b ← checkedAxioms staged
  unless b.size == a.size && b.all (fun ax => a.contains ax) do throwError "Changed staged axioms"
  modifyEnv fun e => selections.addEntry e
    ⟨root, staged, selected.map Prod.fst, before.nodes, before.order.size, mid.nodes⟩
  let finished ← IO.monoMsNow
  logInfo m!"PrimeRoot prepared {before.nodes} → {mid.nodes} compound nodes"
  logInfo m!"PrimeRoot ms sourceAxioms={axiomsDone - started} scan={scanned - axiomsDone} stage={stagedAt - scanned} validate={finished - stagedAt}"

/-- Read the checked selection and pack it in a fresh compiler process.
The local node totals are diagnostics. ERC needs a complete standalone export. -/
def finish (root dest window : Name) (scope : PackingScope := .proofs) : CoreM Unit := do
  let env ← getEnv
  let started ← IO.monoMsNow
  let some saved := (selections.getState env).find? (fun s => s.root == root)
    | throwError "Missing checked substitutions for {root}"
  let staged := saved.staged
  let original ← proofAt env root
  unless original.type.isConstOf `RiemannHypothesis do throwError "Original RH type changed"
  let a ← checkedAxioms root
  let mid ← scanClosure env staged {}
  unless mid.nodes == saved.stagedNodes do throwError "Staged graph mismatch"
  let exchanged ← IO.monoMsNow
  let items ← plan env mid staged window scope
  let planned ← IO.monoMsNow
  let graph ← build env items staged dest mid.graph scope
  let env ← getEnv
  let built ← IO.monoMsNow
  let finalThm ← proofAt env dest
  unless finalThm.type == original.type do throwError "Changed conclusion"
  let b ← checkedAxioms dest
  unless b.size == a.size && b.all (fun ax => a.contains ax) do throwError "Changed axioms"
  let checked ← IO.monoMsNow
  let after ← scanClosure env dest graph
  let mut reached : NameHashSet := {}
  for n in after.order do reached := reached.insert n
  for n in #[window, `RHRedPrimeRoot.uniform_prime_root_window, `RHRedPrimeRoot.fixed_log_root_window] do
    unless reached.contains n do throwError "Missing prime-root supplier {n}"
  unless reached.contains `PrimeSeedAdmissibility.IsPrimeRoot do
    throwError "Missing prime-root predicate"
  for n in after.order do
    if n != dest then
      if let some (.thmInfo th) := env.find? n then
        if th.type == original.type then throwError "Unexpected RH input {n}"
  for n in #[root, staged, `exists_data, `RHRedWeakPNT.radialRH, `RHRedWeakPNT.prime_window,
      `RHInterchange.directRH, `riemannHypothesis, `New.grh] ++ saved.removed do
    if reached.contains n then throwError "Unexpected dependency {n}"
  for item in items do
    if item.embed && reached.contains item.src then throwError "Retained folded input {item.src}"
  logInfo m!"PrimeRoot compound nodes {saved.nodes} → {mid.nodes} → {after.nodes}, declarations {saved.count} → {after.order.size}"
  unless after.nodes < saved.nodes do throwError "No structural reduction"
  let finished ← IO.monoMsNow
  logInfo m!"PrimeRoot ms reload={exchanged - started} plan={planned - exchanged} build={built - planned} validate={checked - built} finalScan={finished - checked} total={finished - started}"

end PrimeRootPacking
