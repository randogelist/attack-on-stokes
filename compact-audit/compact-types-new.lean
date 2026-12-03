import Main
import Lean
open Lean
partial def hashCompactType (e : Expr) : UInt64 :=
  match e with
  | .forallE _ a b bi => mixHash (hash bi) (mixHash (hashCompactType a) (hashCompactType b))
  | .lam _ a b bi => mixHash 7 <| mixHash (hash bi) (mixHash (hashCompactType a) (hashCompactType b))
  | .letE _ t v b dep => mixHash (hash dep) (mixHash (hashCompactType t) (mixHash (hashCompactType v) (hashCompactType b)))
  | .app f x => mixHash (hashCompactType f) (hashCompactType x)
  | .mdata _ b => hashCompactType b
  | .proj n i b => mixHash (hash (n,i)) (hashCompactType b)
  | _ => hash e
run_cmd do
  let env ← getEnv
  let sink ← IO.FS.Handle.mk "/var/tmp/ahvr-tree-compact-reduction/compact-types-new.tsv" .write
  let mods := env.header.moduleNames
  for i in [:mods.size] do
    let m := mods[i]!.toString
    if m == "Main" || m == "Statements" || m.startsWith "Lib." || m.startsWith "New." then
      for ci in env.header.moduleData[i]!.constants do
        let nm := ci.name.toString
        if !nm.startsWith "_private" && !nm.contains "._" then
          sink.putStrLn (m ++ "\t" ++ nm ++ "\t" ++ toString (hashCompactType ci.type))
