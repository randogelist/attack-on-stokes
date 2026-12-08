import Lean.Data.Json.Parser
import Init.System.IO

/-! Native numerical target for the assigned E worker. The files are arithmetic data; a matching
    kernel proof is a separate target. Raw numbers use fixed-width little-endian bytes. -/
namespace Q41ResidueRun

private def assignedSlot : String := "01"
private def exponent : Nat := 136279841
private def shiftCount : Nat := exponent + 1
private def byteCount : Nat := (shiftCount + 6 + 7) / 8
private def firstStep : Nat := 27
private def magic := "Q41-SQUARE-v1-le:".toUTF8

/-- x = h*B+l, B=2^shift, 41*B ≡ 81. Writing h=41*u+v
    folds x to l+v*B+81*u without a division by the 136-million-bit modulus. -/
private def foldOnce (shift mask x : Nat) : Nat :=
  let h := x >>> shift
  let u := h / 41
  (x &&& mask) + ((h - 41*u) <<< shift) + 81*u

private def reduceProduct (shift mask modulus x : Nat) : Nat :=
  let z := foldOnce shift mask (foldOnce shift mask x)
  if z < modulus then z else z - modulus

/-- Balanced splitting prevents a giant natural-number shift for each output byte. -/
private partial def putLE (v count : Nat) (out : ByteArray) : ByteArray := Id.run do
  if count ≤ 128 then
    let mut x := v
    let mut b := out
    for _ in [:count] do
      b := b.push x.toUInt8
      x := x >>> 8
    return b
  let n := count / 2
  let shift := 8*n
  let b := putLE (v &&& ((1 <<< shift) - 1)) n out
  return putLE (v >>> shift) (count - n) b

private partial def getLE (b : ByteArray) (offset count : Nat) : Nat := Id.run do
  if count ≤ 128 then
    let mut x := 0
    for j in [:count] do
      x := (x <<< 8) + b[offset + count - 1 - j]!.toNat
    return x
  let n := count / 2
  return getLE b offset n + (getLE b (offset+n) (count-n) <<< (8*n))

private def failIO {α : Type} (msg : String) : IO α := throw (IO.userError msg)

private def unwrap {α : Type} (e : Except String α) : IO α :=
  match e with
  | .ok a => pure a
  | .error msg => failIO msg

private def checkedSlot : IO (System.FilePath × String) := do
  let some lease ← IO.getEnv "LEANER_NATIVE_LEASE" | failIO "Missing native compiler lease"
  let j ← unwrap (Lean.Json.parse lease)
  let slot ← unwrap ((j.getObjValD "slot").getStr?)
  let version ← unwrap ((j.getObjValD "version").getNat?)
  let req ← unwrap ((j.getObjValD "request").getStr?)
  let boot ← unwrap ((j.getObjValD "boot").getStr?)
  let pid ← unwrap ((j.getObjValD "controller_pid").getNat?)
  let start ← unwrap ((j.getObjValD "controller_start").getNat?)
  let currentBoot ← IO.FS.readFile "/proc/sys/kernel/random/boot_id"
  unless slot == assignedSlot && version == 1 && !req.isEmpty && currentBoot.trimAscii.toString == boot do
    failIO s!"Wrong lease version, boot, request, or slot (requires {assignedSlot})"
  let stat ← IO.FS.readFile s!"/proc/{pid}/stat"
  let some tail := (stat.splitOn ")").getLast? | failIO "Unreadable native controller stat"
  let fields := (tail.splitOn " ").filter (fun x => !x.isEmpty)
  unless fields[19]? == some (toString start) do failIO "Native controller lifetime mismatch"
  let some home ← IO.getEnv "HOME" | failIO "Missing worker HOME"
  let p : System.FilePath := System.FilePath.mk home
  unless p.isAbsolute do failIO "Worker HOME is not absolute"
  return (p / ".local" / "state" / "leaner-unified" / s!"q41-slot{assignedSlot}-v1", req)

private def atomicBytes (out tmp : System.FilePath) (bytes : ByteArray) : IO Unit := do
  IO.FS.withFile tmp .write fun handle => do
    handle.write bytes
    handle.flush
  unless (← IO.FS.readBinFile tmp) == bytes do failIO "Q41 write readback mismatch"
  IO.FS.rename tmp out

private def save (dir : System.FilePath) (step value : Nat) : IO Unit := do
  let b := ByteArray.emptyWithCapacity (magic.size + 4 + byteCount)
  let payload := putLE value byteCount (putLE step 4 (b ++ magic))
  atomicBytes (dir / "square.bin") (dir / "square.tmp") payload

private def initial : Nat := 1 <<< (1 <<< firstStep)

private def restore (dir : System.FilePath) (modulus : Nat) : IO (Nat × Nat) := do
  let p := dir / "square.bin"
  unless (← p.pathExists) do
    save dir firstStep initial
    return (firstStep, initial)
  let md ← p.metadata
  unless md.byteSize == UInt64.ofNat (magic.size + 4 + byteCount) do failIO "Unexpected checkpoint size"
  let b ← IO.FS.readBinFile p
  unless b.size == magic.size + 4 + byteCount && b.extract 0 magic.size == magic do
    failIO "Incompatible Q41 checkpoint header"
  let i := getLE b magic.size 4
  let s := getLE b (magic.size + 4) byteCount
  unless firstStep ≤ i && i ≤ exponent && 0 < s && s < modulus do
    failIO "Noncanonical Q41 checkpoint index or residue"
  if i == firstStep && s != initial then failIO "Q41 initial checkpoint disagrees with 2^(2^27)"
  return (i,s)

private def pow82 (shift mask modulus r : Nat) : Nat :=
  let mul := fun a b => reduceProduct shift mask modulus (a*b)
  let r2 := mul r r
  let r4 := mul r2 r2
  let r8 := mul r4 r4
  let r16 := mul r8 r8
  let r32 := mul r16 r16
  let r64 := mul r32 r32
  mul (mul r64 r16) r2

private def runLocked (dir : System.FilePath) (request : String) : IO Unit := do
  let radix := 1 <<< shiftCount
  let mask := radix - 1
  let modulus := 41*radix - 81
  let (start,s0) ← restore dir modulus
  let mut i := start
  let mut s := s0
  let started ← IO.monoMsNow
  let mut lastSave := started
  IO.eprintln s!"Q41_START slot={assignedSlot} request={request} step={i}/{exponent} state={dir}"
  while i < exponent do
    let product := s*s
    let next := reduceProduct shiftCount mask modulus product
    if i == start then
      unless next == product % modulus do
        failIO "First modular square after startup disagrees with direct division"
      if i == firstStep then
        unless 41 * next == 25 * modulus + (81 <<< 132155614) do
          failIO "Step 28 disagrees with its independent closed-form value"
    s := next
    i := i+1
    if i == start + 1 || i % 16 == 0 || i == exponent then
      let now ← IO.monoMsNow
      if i == start + 1 || now - lastSave ≥ 600000 || i == exponent then
        save dir i s
        lastSave := now
        IO.eprintln s!"Q41_CHECKPOINT slot={assignedSlot} request={request} step={i}/{exponent} advanced={i-start} elapsed_ms={now-started}"
  let r := if s % 2 == 0 then s / 2 else (s+modulus)/2
  let pass := pow82 shiftCount mask modulus r == 1
  let out := dir / "residue.le"
  atomicBytes out (dir / "residue.tmp") (putLE r byteCount (ByteArray.emptyWithCapacity byteCount))
  let line := s!"Q41_NUMERIC_FINISHED slot={assignedSlot} request={request} step={i} R_eq_1={r == 1} R_pow_82_eq_1={pass} residue_le_bytes={byteCount} file={out}"
  atomicBytes (dir / "result.txt") (dir / "result.tmp") (line ++ "\n").toUTF8
  IO.eprintln line

private def run : IO Unit := do
  let (dir,req) ← checkedSlot
  IO.FS.createDirAll dir
  IO.FS.withFile (dir / "run.lock") .append fun lock => do
    unless (← lock.tryLock) do failIO s!"Q41 arithmetic is already running on worker {assignedSlot}"
    try
      runLocked dir req
    finally
      lock.unlock

#eval run

end Q41ResidueRun
