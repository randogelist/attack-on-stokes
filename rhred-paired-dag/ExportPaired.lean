/- Dependency export for the cached FitRoute object. Use Anand's graph format
   with the actual RHRed declaration metric from f69695f1dd, including types,
   opaque bodies and projection owners. No declaration replay or proof changes. -/
import Lean
open Lean
set_option maxHeartbeats 0

private def declKind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "def"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

namespace PairedExport

structure Entry where
  size : Nat
  deps : Array Name
  deriving Inhabited

abbrev Graph := Std.HashMap Name Entry

/-- Count structurally distinct compound nodes within a declaration. Include
    its statement, proof or definition, and the owners of projections. -/
def inspectDecl (ci : ConstantInfo) : IO Entry := do
  let size ← IO.mkRef (0 : Nat)
  let deps ← IO.mkRef ({} : Std.HashSet Name)
  let root := match ci.value? (allowOpaque := true) with
    | some v => mkApp ci.type v
    | none => ci.type
  root.forEach fun e => do
    match e with
    | .const n _ => deps.modify (·.insert n)
    | .proj n _ _ =>
      deps.modify (·.insert n)
      size.modify (· + 1)
    | .app .. | .letE .. | .lam .. | .forallE .. => size.modify (· + 1)
    | _ => pure ()
  -- The artificial application joins the type and body for one traversal.
  return ⟨(← size.get) - (if (ci.value? (allowOpaque := true)).isSome then 1 else 0),
    (← deps.get).toArray⟩

structure Result where
  graph : Graph
  nodes : Nat
  order : Array Name

/-- Iterative DFS with postorder for bottom-up theorem replacement. -/
def scan (env : Environment) (root : Name) (cache : Graph) : IO Result := do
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
    let recd ← match graph[n]? with
      | some r => pure r
      | none => do
        let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
        inspectDecl ci
    if !graph.contains n then graph := graph.insert n recd
    count := count + recd.size
    todo := todo.push (n, true)
    for d in recd.deps do
      if !reached.contains d then todo := todo.push (d, false)
  return ⟨graph, count, order⟩

def endpoint := "RHRed.Twist.viaPaired".toName

def family (m : String) : String :=
  if m.startsWith "Lib." then "Lib"
  else if m.startsWith "New." then "New"
  else if m.startsWith "RHRed." || m == "RHCriterion" || m == "RHInterchange" then "RHRed"
  else if m.startsWith "RHNative." then "RHNative"
  else "other"

def emit (env : Environment) (outPath : String) : IO Unit := do
  let some (.thmInfo th) := env.find? endpoint | throw <| IO.userError "missing viaPaired"
  unless th.levelParams.isEmpty && th.type.isConstOf `RiemannHypothesis do
    throw <| IO.userError "expected the closed RiemannHypothesis statement"
  let mods := env.header.moduleNames.map (fun n => n.toString)
  let modOf := fun (n : Name) =>
    match env.getModuleIdxFor? n with
    | some idx => mods[idx.toNat]!
    | none => "<builtin>"
  unless modOf endpoint == "RHRed.FitRoute" do throw <| IO.userError "wrong endpoint module"
  IO.println "PAIRED_BEGIN RHRed.Twist.viaPaired : RiemannHypothesis"
  let r ← scan env endpoint {}
  IO.println s!"PAIRED_SCAN declarations={r.order.size} compound_nodes={r.nodes}"
  unless r.order.size == 206490 && r.nodes == 144068274 do
    throw <| IO.userError "mismatch with Leaner 02 FitCheck"
  for n in #[`RHRed.Twist.fromPaired, `RHRed.Twist.singletonSupply, `RHRed.Twist.fromLifts,
      `Data.exists_family_covolumeSq_le, `exists_isFitFamily, `Data.heightLe_volume_rows] do
    unless r.graph.contains n do throw <| IO.userError s!"missing dependency {n}"
    IO.println s!"PAIRED_USED {n} module={modOf n}"
  for n in #[`RHRed.windowRH, `RHInterchange.directRH, `riemannHypothesis, `New.grh,
      `RHRed.combinedRH, `RHRed.reducedRH, `Data.integral_forms_long, `Data.heightLe_volume_ratio_sq,
      `RHNative.CompactPrimeError.star_inequality,
      `RHNative.CompactPrimeError.eventually_primeError_le_rpow, `sorryAx] do
    if r.graph.contains n then throw <| IO.userError s!"unexpected dependency {n}"
  let h ← IO.FS.Handle.mk outPath .write
  h.putStr "{\"root_module\":\"RHRed.FitRoute\",\"roots\":[\"RHRed.Twist.viaPaired\"],\"skip_prefixes\":[],\"nodes\":[\n"
  let mut pos := 0
  let mut edges := 0
  -- Induced subgraph on project modules. Still traverse every library declaration.
  let mut projectDecls := 0
  let mut projectEdges := 0
  let mut projectTerms := 0
  let mut projectModules : Std.HashSet String := {}
  let mut projectBoundary : NameHashSet := {}
  let mut boundaryNames := 0
  let mut seen : NameHashSet := {}
  let mut axs : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  let mut groups : Std.HashMap String Nat := {}
  let mut sizes : Std.HashMap String Nat := {}
  let mut importsByMod : Std.HashMap String (Std.HashSet String) := {}
  for cur in r.order do
    let some ci := env.find? cur | throw <| IO.userError s!"missing declaration {cur}"
    let m := modOf cur
    let g := family m
    let some entry := r.graph[cur]? | throw <| IO.userError s!"missing entry {cur}"
    if g != "other" then
      projectDecls := projectDecls + 1
      projectTerms := projectTerms + entry.size
      projectModules := projectModules.insert m
    if let .axiomInfo _ := ci then axs := axs.push cur.toString
    counts := counts.insert m (counts.getD m 0 + 1)
    groups := groups.insert g (groups.getD g 0 + 1)
    sizes := sizes.insert g (sizes.getD g 0 + entry.size)
    let mut links := importsByMod.getD m {}
    let mut ds : Array String := #[]
    for d in entry.deps do
      if d == cur then continue
      unless seen.contains d do throw <| IO.userError s!"non-DAG edge {cur} -> {d}"
      ds := ds.push d.toString
      let md := modOf d
      if g != "other" then
        if family md != "other" then
          projectEdges := projectEdges + 1
        else if !projectBoundary.contains d then
          projectBoundary := projectBoundary.insert d
          boundaryNames := boundaryNames + 1
      if md != m then links := links.insert md
    seen := seen.insert cur
    importsByMod := importsByMod.insert m links
    if cur == endpoint then IO.println s!"PAIRED_DIRECT {ds}"
    if pos != 0 then h.putStr ",\n"
    h.putStr (Json.mkObj [("name", toJson cur.toString), ("kind", toJson (declKind ci)),
      ("module", toJson m), ("deps", toJson ds), ("compound_nodes", toJson entry.size), ("external_dep_count", toJson (0 : Nat))]).compress
    edges := edges + ds.size
    pos := pos + 1
  h.putStr "\n],\"modules\":["
  let mut firstMod := true
  for (m, count) in counts.toList do
    if !firstMod then h.putStr ","
    firstMod := false
    let links := (importsByMod.getD m {}).toList.toArray.qsort (· < ·)
    h.putStr (Json.mkObj [("module", toJson m), ("decl_count", toJson count),
      ("imports_in_cone", toJson links)]).compress
  axs := axs.qsort (· < ·)
  h.putStr "],\"axioms\":"
  h.putStr (toJson axs).compress
  h.putStr ",\"external_boundary_count\":0,\"summary\":"
  h.putStr (Json.mkObj [("nodes", toJson pos), ("compound_nodes", toJson r.nodes), ("edges", toJson edges),
    ("modules", toJson counts.size), ("axioms", toJson axs.size),
    ("project_nodes", toJson projectDecls), ("project_edges", toJson projectEdges),
    ("project_compound_nodes", toJson projectTerms), ("project_modules", toJson projectModules.size),
    ("project_boundary_decls", toJson boundaryNames)]).compress
  h.putStrLn "}"
  h.flush
  unless axs == #["Classical.choice", "Quot.sound", "propext"] do
    throw <| IO.userError s!"unexpected axiom list {axs}"
  for g in #["RHRed", "RHNative", "Lib", "New", "other"] do
    IO.println s!"PAIRED_GROUP {g} declarations={groups.getD g 0} compound_nodes={sizes.getD g 0}"
  IO.println s!"PAIRED_PROJECT declarations={projectDecls} edges={projectEdges} modules={projectModules.size} compound_nodes={projectTerms} external_declarations={boundaryNames}"
  IO.println s!"PAIRED_GRAPH nodes={pos} edges={edges} modules={counts.size} compound_nodes={r.nodes} axioms={axs}"

end PairedExport

def main (args : List String) : IO Unit := do
  let [outPath] := args | throw <| IO.userError "expected one output path"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `RHRed.FitRoute }] {}
  PairedExport.emit env outPath
