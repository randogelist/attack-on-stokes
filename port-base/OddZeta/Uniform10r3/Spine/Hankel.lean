import OddZeta.Uniform10r3.Spine.Comparison
import OddZeta.Final.ZetaReadout

/-!
The actual sequence of square Hankel matrices in the 10r/3 draft.
All indices are natural numbers. The scale parameter t gives M = 20 t.
-/
noncomputable section
namespace UniformOddZeta

def M (t : ℕ) := 20 * t
def poleEnd (t : ℕ) := 14 * t
def halfDegree (r t : ℕ) := (7 * cutoff r - 10 * r) * t
def defect (r : ℕ) := (r + width r) / 2
def size (r t : ℕ) := halfDegree r t + 1 - defect r

theorem degree_identity (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    2 * halfDegree r t + r * M t = cutoff r * poleEnd t := by
  obtain ⟨_, _, h, _, _⟩ := cutoff_spec r hr h3
  have he : 2 * (7 * cutoff r - 10 * r) + 20 * r = 14 * cutoff r := by omega
  unfold halfDegree M poleEnd
  calc
    _ = (2 * (7 * cutoff r - 10 * r) + 20 * r) * t := by ring
    _ = _ := by rw [he]; ring

theorem size_exact (r t : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (ht : 1 ≤ t) :
    size r t + defect r = halfDegree r t + 1 ∧ 0 < size r t := by
  obtain ⟨_, _, h, _, _⟩ := cutoff_spec r hr h3
  have he : defect r ≤ 7 * cutoff r - 10 * r := by
    unfold defect
    unfold cutoff at h ⊢
    omega
  have ht' : defect r ≤ halfDegree r t :=
    he.trans (Nat.le_mul_of_pos_right _ ht)
  unfold size
  exact ⟨by omega, by omega⟩

def D (b : ℕ) (x : ℝ) : ℝ :=
  x * ∏ j ∈ Finset.range b, (x - (j + 1 : ℕ)) * (x + (j + 1 : ℕ))

def weight (r t : ℕ) (x : ℝ) : ℝ :=
  x * D (M t) x ^ r / D (poleEnd t) x ^ cutoff r

/-- An iterated derivative divided by h! is the Taylor coefficient used in the paper. -/
def moment (r t e : ℕ) : ℝ :=
  ∑' m : ℕ, iteratedDeriv (r - 1) (fun x : ℝ => weight r t x * (x ^ 2) ^ e)
    (↑(M t + 1 + m) : ℝ) / (Nat.factorial (r - 1) : ℝ)

abbrev Pick (r t : ℕ) := Fin (size r t) ↪ Fin (halfDegree r t + 1)

def block (r t : ℕ) (I J : Pick r t) : Matrix (Fin (size r t)) (Fin (size r t)) ℝ :=
  Matrix.of fun i j => moment r t ((I i).val + (J j).val)

def delta (r t : ℕ) (I J : Pick r t) := (block r t I J).det

def scaledLog (r t : ℕ) (v : ℝ) : ℝ :=
  Real.log |v| / ((r : ℝ) * (M t : ℝ)) ^ 2 +
    2 * C (ratio r) ^ 2 * Real.log (M t)

def RatValue (v : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = v
def RationalWindow (r : ℕ) : Prop :=
  ∀ s : ℕ, Window r s → RatValue (OddZeta.zetaR s)

def Indices (r : ℕ) := (Finset.Icc (r + 2) (cutoff r - 2)).filter Odd

def IsForm (r : ℕ) (x : ℝ) : Prop :=
  ∃ (a : ℚ) (b : ℕ → ℚ), x = (a : ℝ) +
    ∑ s ∈ Indices r, (b s : ℝ) * OddZeta.zetaR s

theorem rational_form {r : ℕ} (hr : Odd r) (h : RationalWindow r) {x : ℝ}
    (hx : IsForm r x) : RatValue x := by
  classical
  obtain ⟨a, b, he⟩ := hx
  have hh : ∀ s : ℕ, ∃ q : ℚ, s ∈ Indices r → (q : ℝ) = OddZeta.zetaR s := by
    intro s
    by_cases hs : s ∈ Indices r
    · obtain ⟨q, hq⟩ := h s ((window_finset r s hr).mp hs)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun hs' => False.elim (hs hs')⟩
  choose q hq using hh
  refine ⟨a + ∑ s ∈ Indices r, b s * q s, ?_⟩
  rw [he]
  push_cast
  exact congrArg ((a : ℝ) + ·) (Finset.sum_congr rfl fun s hs =>
    congrArg ((b s : ℝ) * ·) (hq s hs))

theorem rational_minor {r t : ℕ} (hr : Odd r) (h : RationalWindow r)
    (hexp : ∀ e ≤ 2 * halfDegree r t, IsForm r (moment r t e)) (I J : Pick r t) :
    RatValue (delta r t I J) := by
  classical
  have ent : ∀ i j, RatValue (block r t I J i j) := by
    intro i j
    have hi := (I i).isLt
    have hj := (J j).isLt
    exact rational_form hr h (hexp ((I i).val + (J j).val) (by omega))
  unfold RatValue at ent
  choose B hB using ent
  let R : Matrix (Fin (size r t)) (Fin (size r t)) ℚ := Matrix.of B
  have he : (Rat.castHom ℝ).mapMatrix R = block r t I J := by
    ext i j
    exact hB i j
  refine ⟨R.det, ?_⟩
  change (Rat.castHom ℝ) R.det = (block r t I J).det
  rw [RingHom.map_det, he]

end UniformOddZeta
