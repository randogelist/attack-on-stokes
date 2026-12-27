import LihWang.WX02.Spine.TableCells
import LihWang.WX02.Spine.TableControl

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

def controlOK (p : ℕ) : Bool := book.run 350 (block p) (controlForm p) (target p)

private theorem control0 : controlOK 0 = true := by decide +kernel
private theorem control1 : controlOK 1 = true := by decide +kernel
private theorem control2 : controlOK 2 = true := by decide +kernel
private theorem control3 : controlOK 3 = true := by decide +kernel
private theorem control4 : controlOK 4 = true := by decide +kernel
private theorem control5 : controlOK 5 = true := by decide +kernel
private theorem control6 : controlOK 6 = true := by decide +kernel
private theorem control7 : controlOK 7 = true := by decide +kernel
private theorem control8 : controlOK 8 = true := by decide +kernel
private theorem control9 : controlOK 9 = true := by decide +kernel
private theorem control10 : controlOK 10 = true := by decide +kernel
private theorem control11 : controlOK 11 = true := by decide +kernel
private theorem control12 : controlOK 12 = true := by decide +kernel
private theorem control13 : controlOK 13 = true := by decide +kernel
private theorem control14 : controlOK 14 = true := by decide +kernel
private theorem control15 : controlOK 15 = true := by decide +kernel
private theorem control16 : controlOK 16 = true := by decide +kernel
private theorem control17 : controlOK 17 = true := by decide +kernel
private theorem control18 : controlOK 18 = true := by decide +kernel
private theorem control19 : controlOK 19 = true := by decide +kernel
private theorem control20 : controlOK 20 = true := by decide +kernel
private theorem control21 : controlOK 21 = true := by decide +kernel
private theorem control22 : controlOK 22 = true := by decide +kernel
private theorem control23 : controlOK 23 = true := by decide +kernel
private theorem control24 : controlOK 24 = true := by decide +kernel
private theorem control25 : controlOK 25 = true := by decide +kernel
private theorem control26 : controlOK 26 = true := by decide +kernel
private theorem control27 : controlOK 27 = true := by decide +kernel
private theorem control28 : controlOK 28 = true := by decide +kernel
private theorem control29 : controlOK 29 = true := by decide +kernel
private theorem control30 : controlOK 30 = true := by decide +kernel
private theorem control31 : controlOK 31 = true := by decide +kernel
private theorem control32 : controlOK 32 = true := by decide +kernel
private theorem control33 : controlOK 33 = true := by decide +kernel
private theorem control34 : controlOK 34 = true := by decide +kernel

theorem allControls (p : ℕ) (hp : p < 35) : controlOK p = true := by
  interval_cases p
  · exact control0
  · exact control1
  · exact control2
  · exact control3
  · exact control4
  · exact control5
  · exact control6
  · exact control7
  · exact control8
  · exact control9
  · exact control10
  · exact control11
  · exact control12
  · exact control13
  · exact control14
  · exact control15
  · exact control16
  · exact control17
  · exact control18
  · exact control19
  · exact control20
  · exact control21
  · exact control22
  · exact control23
  · exact control24
  · exact control25
  · exact control26
  · exact control27
  · exact control28
  · exact control29
  · exact control30
  · exact control31
  · exact control32
  · exact control33
  · exact control34

def genOK (q g : ℕ) : Bool := book.run 350 q (expanded (catalogue g)) (column q g)

theorem consOK {f : ℕ → Bool} {x : ℕ} {l : List ℕ} (a : f x = true) (b : l.all f = true) :
  (x::l).all f = true := by simp [a,b]

end LihWang.WX02.SixReplay.Reduction
end
