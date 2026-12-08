import Lean.Data.Json.Parser
import Init.System.IO

/-! Read-only inspection of the persistent Q41 numerical state on the assigned
E worker. This target never starts, resumes, rewrites, or deletes the residue
computation. -/
namespace Q41ResidueStatus

private def assignedSlot : String := "01"
private def magic := "Q41-SQUARE-v1-le:".toUTF8

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError msg)

private def unwrap {α : Type} (e : Except String α) : IO α :=
  match e with
  | .ok a => pure a
  | .error msg => failIO msg

private def checkedState : IO (System.FilePath × String) := do
  let some lease ← IO.getEnv "LEANER_NATIVE_LEASE" |
    failIO "Missing native compiler lease"
  let j ← unwrap (Lean.Json.parse lease)
  let slot ← unwrap ((j.getObjValD "slot").getStr?)
  let version ← unwrap ((j.getObjValD "version").getNat?)
  let req ← unwrap ((j.getObjValD "request").getStr?)
  let boot ← unwrap ((j.getObjValD "boot").getStr?)
  let pid ← unwrap ((j.getObjValD "controller_pid").getNat?)
  let start ← unwrap ((j.getObjValD "controller_start").getNat?)
  let currentBoot ← IO.FS.readFile "/proc/sys/kernel/random/boot_id"
  unless slot == assignedSlot && version == 1 && !req.isEmpty &&
      currentBoot.trimAscii.toString == boot do
    failIO s!"Wrong lease version, boot, request, or slot (requires {assignedSlot})"
  let stat ← IO.FS.readFile s!"/proc/{pid}/stat"
  let some tail := (stat.splitOn ")").getLast? |
    failIO "Unreadable native controller stat"
  let fields := (tail.splitOn " ").filter (fun x => !x.isEmpty)
  unless fields[19]? == some (toString start) do
    failIO "Native controller lifetime mismatch"
  let some home ← IO.getEnv "HOME" | failIO "Missing worker HOME"
  let p : System.FilePath := System.FilePath.mk home
  unless p.isAbsolute do failIO "Worker HOME is not absolute"
  return (p / ".local" / "state" / "leaner-unified" /
    s!"q41-slot{assignedSlot}-v1", req)

private def getLE4 (b : ByteArray) (offset : Nat) : Nat := Id.run do
  let mut x := 0
  for j in [:4] do
    x := x + (b[offset + j]!.toNat <<< (8 * j))
  return x

private def run : IO Unit := do
  let (dir, request) ← checkedState
  let checkpoint := dir / "square.bin"
  let result := dir / "result.txt"
  unless ← checkpoint.pathExists do
    IO.eprintln s!"Q41_STATE slot={assignedSlot} request={request} checkpoint=missing state={dir}"
    return
  let b ← IO.FS.readBinFile checkpoint
  unless b.size ≥ magic.size + 4 && b.extract 0 magic.size == magic do
    failIO "Incompatible Q41 checkpoint header"
  let step := getLE4 b magic.size
  let md ← checkpoint.metadata
  let resultExists ← result.pathExists
  IO.eprintln s!"Q41_STATE slot={assignedSlot} request={request} checkpoint=present step={step} bytes={md.byteSize} result_present={resultExists} state={dir}"
  if resultExists then
    let line ← IO.FS.readFile result
    IO.eprintln s!"Q41_RESULT {line.trimAscii.toString}"

#eval run

end Q41ResidueStatus
