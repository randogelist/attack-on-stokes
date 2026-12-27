import HLChan.Signed599.Spine.Cells
import HLChan.Signed599.Spine.Expansion
import HLChan.Signed599.Spine.Labels

/-! The two concrete signed sums. The same b and prescribed list occur
on both sides. The two free lists and the two labels are ordered. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.Signed599

def patternOK (k b : ℕ) (xs : List ℕ) : Prop :=
  (b :: xs).Nodup ∧ ∀ l ∈ Finset.range (k + 1), Nat.Prime l →
    ∃ a ∈ Finset.range l, ∀ x ∈ (b :: xs), x % l ≠ a

abbrev Label := List ℕ × ℕ × ℕ

def side (prune : Bool) (k d t X B b : ℕ) (xs : List ℕ) (u : Label) : ℚ :=
  labelWeight t u * exKernelWith prune k d X B b u.2.2 u.2.1 xs u.1

def labelPair (prune anchorCut : Bool) (i k d t X B b : ℕ)
    (xs ys : List ℕ) (u v : Label) : ℚ :=
  if labelKeep423 i k X B u v ∧
      (anchorCut = false ∨ labelKeep531 i k X b xs ys u v) then
    side prune k d t X B b xs u * side prune k d t X B b ys v
  else 0

def weightedPair (prune anchorCut : Bool) (i k d t X B b : ℕ)
    (fixed left right : List ℕ) : ℚ :=
  let xs := fixed ++ left
  let ys := fixed ++ right
  let S := labels i k X B b
  if patternOK k b xs ∧ patternOK k b ys then
    cellWeight k d B b fixed left right *
      ∑ u ∈ S, ∑ v ∈ S, labelPair prune anchorCut i k d t X B b xs ys u v
  else 0

def atMaximum (prune anchorCut : Bool) (i k d t X B b : ℕ) : ℚ :=
  let earlier := Finset.Ico 1 b
  let free := words (k - d) earlier
  ∑ fixed ∈ words (d - 1) earlier,
    ∑ left ∈ free, ∑ right ∈ free,
      weightedPair prune anchorCut i k d t X B b fixed left right

/-- Equation (526) after expansion. There is no factorial here. -/
def value (prune anchorCut : Bool) (i N : ℕ) : ℚ :=
  let k := order i
  let d := prescribed i
  let B := widthB i N
  (∑ b ∈ Finset.Icc 1 B, atMaximum prune anchorCut i k d (root i N)
    (lengthX i N) B b) / (B : ℚ) ^ (2 * k - d)

def V565 (i N : ℕ) : ℚ := value false true i N
def V599 (i N : ℕ) : ℚ := value true true i N

/-- Amount removed by (597) before restoring the restriction on the anchors. -/
def removed (i N : ℕ) : ℚ := value false false i N - value true false i N

/-- Contribution excluded by (531) with the indicated choice of (597). -/
def boundary (prune : Bool) (i N : ℕ) : ℚ :=
  value prune false i N - value prune true i N

theorem restore_anchors (i N : ℕ) :
    V565 i N - V599 i N = removed i N - boundary false i N + boundary true i N := by
  unfold V565 V599 removed boundary
  ring

end MasterPackage.HardyLittlewood.Signed599
end
