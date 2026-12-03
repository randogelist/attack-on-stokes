from pathlib import Path
import sys,os,subprocess as sp
r=Path('/var/tmp/ahvr-tree-compact-reduction')
old=Path('/var/tmp/priority-base-native-4a8238d/07-AHVRPNT-Assembly/source/LeanCutout/CompilePackets/AHVRPNT')
new=r/'compact-trial/LeanCutout/CompilePackets/AHVRPNT'
a=sys.argv[1]
pak=old if a=='old' else new
out=r/('compact-types-'+a+'.tsv')
f=r/('compact-types-'+a+'.lean')
s='''import Main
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
  let env <- getEnv
  let sink <- IO.FS.Handle.mk "@@FILE@@" .write
  let mods := env.header.moduleNames
  for i in [:mods.size] do
    let m := mods[i]!.toString
    if m == "Main" || m == "Statements" || m.startsWith "Lib." || m.startsWith "New." then
      for ci in env.header.moduleData[i]!.constants do
        let nm := ci.name.toString
        if !nm.startsWith "_private" && !nm.contains "._" then
          sink.putStrLn (m ++ "\\t" ++ nm ++ "\\t" ++ toString (hashCompactType ci.type))
'''.replace('<-',chr(8592)).replace('@@FILE@@',str(out))
f.write_text(s)
paths=[pak/'packages/GRH/.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in (old/'.lake/packages').iterdir()]
env={**os.environ,'LEAN_PATH':':'.join(map(str,paths))}
p=sp.run(['taskset','-c','8','/opt/lean/toolchains/lean-4.33.0-linux/bin/lean','-j1',str(f)],env=env,cwd=r)
raise SystemExit(p.returncode)