import Std

def main (args : List String) : IO UInt32 := do
  match args with
  | [src, dst] =>
      let txt ← IO.FS.readFile src
      let cLeft := (txt.splitOn "ite_eq_left").length - 1
      let cRight := (txt.splitOn "ite_eq_right").length - 1
      IO.println s!"COMPAT_PATCH_ITE_EQ_LEFT_COUNT={cLeft}"
      IO.println s!"COMPAT_PATCH_ITE_EQ_RIGHT_COUNT={cRight}"
      if cLeft != 1 || cRight != 1 then
        IO.println "COMPAT_PATCH_COUNT=FAIL_EXPECTED_1_EACH"
        return 2
      let patched := (txt.replace "ite_eq_left" "if_pos").replace "ite_eq_right" "if_neg"
      IO.FS.writeFile dst patched
      IO.println "COMPAT_PATCH_WRITE=PASS"
      return 0
  | _ =>
      IO.println "USAGE=PatchSource.lean SOURCE DEST"
      return 3
