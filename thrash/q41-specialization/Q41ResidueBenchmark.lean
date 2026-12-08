import Lean.Data.Json.Parser
import Init.System.IO

/-! Read-only timing of one Q41 modular squaring from the persisted checkpoint.
The target does not save, advance, replace, or delete the checkpoint. -/
namespace Q41ResidueBenchmark

private def assignedSlot : String := "01"
private def exponent : Nat := 136279841
private def shiftCount : Nat := exponent + 1
private def byteCount : Nat := (shiftCount + 6 + 7) / 8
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

private partial def getLE (b : ByteArray) (offset count : Nat) : Nat := Id.run do
  if count ≤ 128 then
    let mut x := 0
    for j in [:count] do
      x := (x <<< 8) + b[offset + count - 1 - j]!.toNat
    return x
  let n := count / 2
  return getLE b offset n + (getLE b (offset + n) (count - n) <<< (8 * n))

private def foldOnce (shift mask x : Nat) : Nat :=
  let h := x >>> shift
  let u := h / 41
  (x &&& mask) + ((h - 41 * u) <<< shift) + 81 * u

private def reduceProduct (shift mask modulus x : Nat) : Nat :=
  let z := foldOnce shift mask (foldOnce shift mask x)
  if z < modulus then z else z - modulus

private def run : IO Unit := do
  let (dir, request) ← checkedState
  let checkpoint := dir / "square.bin"
  unless ← checkpoint.pathExists do
    failIO s!"Missing Q41 checkpoint at {checkpoint}"
  let b ← IO.FS.readBinFile checkpoint
  unless b.size == magic.size + 4 + byteCount &&
      b.extract 0 magic.size == magic do
    failIO "Incompatible Q41 checkpoint"
  let step := getLE b magic.size 4
  let s := getLE b (magic.size + 4) byteCount
  let radix := 1 <<< shiftCount
  let mask := radix - 1
  let modulus := 41 * radix - 81
  unless 0 < s && s < modulus do failIO "Noncanonical Q41 checkpoint residue"
  let started ← IO.monoMsNow
  let product := s * s
  let next := reduceProduct shiftCount mask modulus product
  let finished ← IO.monoMsNow
  unless 0 < next && next < modulus do failIO "Noncanonical benchmark output"
  IO.eprintln s!"Q41_ONE_SQUARE slot={assignedSlot} request={request} input_step={step} output_step={step + 1} elapsed_ms={finished - started} checkpoint_unchanged=true"

#eval run

end Q41ResidueBenchmark
