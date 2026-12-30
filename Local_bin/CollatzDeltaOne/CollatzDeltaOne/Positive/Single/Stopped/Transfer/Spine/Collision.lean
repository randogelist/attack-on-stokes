import Mathlib

/-!
Finite collision and weighted moment estimates for NC114.
Use a finite type of retained atoms. A bin records the length and
residue. The law may have total mass less than one.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]

/-- Break equal-offset ties by the atom index. -/
def earlier (Z : ι → ℝ) (i j : ι) : Prop :=
  Z i < Z j ∨ (Z i = Z j ∧ i ≤ j)

private theorem earlier_total (Z : ι → ℝ) (i j : ι) :
    earlier Z i j ∨ earlier Z j i := by
  rcases lt_trichotomy (Z i) (Z j) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total i j with hij | hji
    · exact Or.inl (Or.inr ⟨h,hij⟩)
    · exact Or.inr (Or.inr ⟨h.symm,hji⟩)
  · exact Or.inr (Or.inl h)

def binAtoms (label : ι → κ) (z : κ) : Finset ι :=
  univ.filter fun i => label i = z

def binMass (label : ι → κ) (p : ι → ℝ) (z : κ) : ℝ :=
  ∑ i ∈ binAtoms label z, p i

def cumulative (label : ι → κ) (Z p : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ (binAtoms label (label i)).filter (fun j => earlier Z j i), p j

/-- Count each ordered pair against its later endpoint. The diagonal
is allowed twice. -/
private theorem ordered_square (s : Finset ι) (Z p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i)^2 ≤
      2 * ∑ i ∈ s, (∑ j ∈ s.filter (fun j => earlier Z j i), p j) * p i := by
  let f (i j : ι) : ℝ := if earlier Z j i then p j * p i else 0
  have pair (i j : ι) : p i * p j ≤ f i j + f j i := by
    have hn (a b : ι) : 0 ≤ f a b := by
      unfold f
      split
      · exact mul_nonneg (hp b) (hp a)
      · exact le_rfl
    rcases earlier_total Z i j with h | h
    · have he : f j i = p i * p j := if_pos h
      rw [he]
      exact le_add_of_nonneg_left (hn i j)
    · have he : f i j = p j * p i := if_pos h
      rw [he,mul_comm (p j) (p i)]
      exact le_add_of_nonneg_right (hn j i)
  have he (i : ι) :
      ∑ j ∈ s, f i j = (∑ j ∈ s.filter (fun j => earlier Z j i), p j) * p i := by
    rw [sum_mul, sum_filter] <;> rfl
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, p i * p j := by rw [sq, sum_mul]; simp only [mul_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
    _ = (∑ i ∈ s, ∑ j ∈ s, f i j) + (∑ i ∈ s, ∑ j ∈ s, f j i) := by
      simp only [sum_add_distrib]
    _ = 2 * ∑ i ∈ s, ∑ j ∈ s, f i j := by
      rw [two_mul]
      have hswap : (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j := by
        rw [sum_comm]
      rw [hswap]
    _ = _ := by simp only [he]

private theorem regroup (label : ι → κ) (f : ι → ℝ) :
    (∑ z, ∑ i ∈ binAtoms label z, f i) = ∑ i, f i := by
  simp only [binAtoms, sum_filter]
  rw [sum_comm]
  simp

/-- The factor m is the number of residues. This statement keeps the
length weights arbitrary, including zero weights. -/
theorem weighted_collision (label : ι → κ) (Z p : ι → ℝ) (w : κ → ℝ)
    {m : ℝ} (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (hw : ∀ z, 0 ≤ w z)
    (hc : ∀ i, cumulative label Z p i ≤ (1 + Z i) / m) :
    m * (∑ z, w z * (binMass label p z)^2) ≤
      2 * ∑ i, w (label i) * (1 + Z i) * p i := by
  rw [← regroup label (fun i => w (label i) * (1 + Z i) * p i), mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro z _
  have h := ordered_square (binAtoms label z) Z p hp
  unfold binMass
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (hw z)) hm.le) ?_
  simp only [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  have hi' : label i = z := (mem_filter.mp hi).2
  have hb : m * cumulative label Z p i ≤ 1 + Z i := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (hc i)
  unfold cumulative at hb
  rw [hi'] at hb ⊢
  calc
    _ = 2 * (w z * (m * (∑ j ∈ (binAtoms label z).filter
          (fun j => earlier Z j i), p j)) * p i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (hw z)) (hp i))
      (by norm_num)

/-- A sufficient first moment bound, with 1.52 written as a rational. -/
theorem nc114 (label : ι → κ) (Z p : ι → ℝ) (w : κ → ℝ)
    {m a : ℝ} (hm : 0 < m) (hp : ∀ i, 0 ≤ p i) (hw : ∀ z, 0 ≤ w z)
    (hc : ∀ i, cumulative label Z p i ≤ (1 + Z i) / m)
    (hfirst : (∑ i, w (label i) * (1 + Z i) * p i) ≤ (152/100) * (2 + 18*a)) :
    m * (∑ z, w z * (binMass label p z)^2) ≤ 2 * (152/100) * (2 + 18*a) := by
  refine (weighted_collision label Z p w hm hp hw hc).trans ?_
  rw [mul_assoc (2:ℝ) (152/100)]
  exact mul_le_mul_of_nonneg_left hfirst (by norm_num)

/-! Derivation of the cumulative bound from the spacing of integer offsets. -/

/-- In one bin the distinct integer codes lie in one arithmetic progression.
For words of fixed length k take d = 2^k and code i = d * Z i. -/
theorem cumulative_of_progression (label : ι → κ) (Z p : ι → ℝ)
    (d : κ → ℝ) (code : ι → ℕ) {m : ℕ} (hm : 0 < m)
    (hd : ∀ z, (m : ℝ) ≤ d z) (hp : ∀ i, p i ≤ 1 / d (label i))
    (hcode : ∀ i, (code i : ℝ) = d (label i) * Z i)
    (hres : ∀ i j, label i = label j → code i % m = code j % m)
    (hinj : ∀ i j, label i = label j → code i = code j → i = j)
    (i : ι) : cumulative label Z p i ≤ (1 + Z i) / (m : ℝ) := by
  let s := (binAtoms label (label i)).filter (fun j => earlier Z j i)
  let q (j : ι) := code j / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : 0 < d (label i) := hm'.trans_le (hd _)
  have same {j : ι} (hj : j ∈ s) : label j = label i :=
    (mem_filter.mp (mem_filter.mp hj).1).2
  have inj : Set.InjOn q (↑s : Set ι) := by
    intro j hj k hk he
    have h := (same hj).trans (same hk).symm
    apply hinj j k h
    change code j / m = code k / m at he
    have heq := Nat.mod_add_div (code j) m
    rw [hres j k h, he, Nat.mod_add_div] at heq
    exact heq.symm
  have sub : s.image q ⊆ range (q i + 1) := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    have hz : Z j ≤ Z i := by
      rcases (mem_filter.mp hj).2 with h | h
      · exact h.le
      · exact h.1.le
    have hji : (code j : ℝ) ≤ (code i : ℝ) := by
      rw [hcode j, hcode i, same hj]
      exact mul_le_mul_of_nonneg_left hz hd'.le
    have hji' : code j ≤ code i := by exact_mod_cast hji
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hji'))
  have hcard := card_le_card sub
  rw [card_image_of_injOn inj, card_range] at hcard
  have hnum : m * s.card ≤ code i + m := by
    refine (Nat.mul_le_mul_left m hcard).trans ?_
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le (code i) m) _
  have hreal : (m : ℝ) * (s.card : ℝ) ≤ (code i : ℝ) + m := by exact_mod_cast hnum
  rw [hcode i] at hreal
  change (∑ j ∈ s, p j) ≤ _
  calc
    _ ≤ ∑ _j ∈ s, 1 / d (label i) := by
      refine sum_le_sum ?_
      intro j hj
      simpa only [same hj] using hp j
    _ = (s.card : ℝ) / d (label i) := by
      rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hd' hm']
      linarith only [hreal, hd (label i)]

/-! First moments of the retained prefixes. -/

variable {B : Type} [Fintype B]

/-- Condition on the first 2j₀ bits. The early offset U is truncated
before taking its first moment. The reference law P can include atoms
discarded later, so only an upper bound on the conditional weight is used. -/
theorem first_moment (earlyCell : ι → B) (Z p W : ι → ℝ) (U P : B → ℝ) {a : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ W i) (hu : ∀ b, 0 ≤ U b)
    (hoff : ∀ i, Z i ≤ 1 + U (earlyCell i))
    (hcond : ∀ b, (∑ i ∈ binAtoms earlyCell b, W i * p i) ≤ (152/100) * P b)
    (hmass : (∑ b, P b) ≤ 1) (hmoment : (∑ b, U b * P b) ≤ 18*a) :
    (∑ i, W i * (1 + Z i) * p i) ≤ (152/100) * (2 + 18*a) := by
  rw [← regroup earlyCell (fun i => W i * (1 + Z i) * p i)]
  calc
    _ ≤ ∑ b, (2 + U b) * ((152/100) * P b) := by
      refine sum_le_sum ?_
      intro b _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hcond b)
        (add_nonneg (by norm_num) (hu b)))
      rw [mul_sum]
      refine sum_le_sum ?_
      intro i hi
      have he : earlyCell i = b := (mem_filter.mp hi).2
      have hz := hoff i
      rw [he] at hz
      rw [mul_right_comm (W i), mul_comm (W i * p i)]
      exact mul_le_mul_of_nonneg_right (by linarith only [hz]) (mul_nonneg (hw i) (hp i))
    _ = (152/100) * (2 * (∑ b, P b) + ∑ b, U b * P b) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hmass,hmoment]) (by norm_num)


/-- Retained prefix data for one cut. The integer code checks spacing
inside each bin. The shorter prefix supplies a first moment estimate. -/
def AtomBounds {m k : ℕ} (a : ℝ) (w : Fin k → ℝ) (α : Fin k → Fin m → ℝ) : Prop :=
  ∃ (n h : ℕ) (label : Fin n → Fin k × Fin m) (Z p : Fin n → ℝ)
    (d : Fin k × Fin m → ℝ) (code : Fin n → ℕ)
    (earlyCell : Fin n → Fin h) (U P : Fin h → ℝ),
    (∀ b z, α b z = binMass label p (b,z)) ∧
    (∀ i, 0 ≤ p i) ∧ (∀ z, (m : ℝ) ≤ d z) ∧ (∀ i, p i ≤ 1 / d (label i)) ∧
    (∀ i, (code i : ℝ) = d (label i) * Z i) ∧
    (∀ i j, label i = label j → code i % m = code j % m) ∧
    (∀ i j, label i = label j → code i = code j → i = j) ∧
    (∀ b, 0 ≤ U b) ∧ (∀ i, Z i ≤ 1 + U (earlyCell i)) ∧
    (∀ b, (∑ i ∈ binAtoms earlyCell b, w (label i).1 * p i) ≤ (152/100) * P b) ∧
    (∑ b, P b) ≤ 1 ∧ (∑ b, U b * P b) ≤ 18*a

theorem atom_energy {m k : ℕ} {a : ℝ} {w : Fin k → ℝ} {α : Fin k → Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ b, 0 < w b) (ha : AtomBounds a w α) :
    (∑ b, w b * ((m:ℝ) * ∑ z, α b z ^ 2)) ≤ 2 * (152/100) * (2 + 18*a) := by
  obtain ⟨n,h,label,Z,p,d,code,earlyCell,U,P,he,hp,hd,hp',hcode,hres,hinj,hu,ho,hc,hmass,hmom⟩ := ha
  have hc' := cumulative_of_progression label Z p d code hm hd hp' hcode hres hinj
  have hf := first_moment earlyCell Z p (fun i => w (label i).1) U P hp
    (fun i => (hw _).le) hu ho hc hmass hmom
  have hs := nc114 label Z p (fun z => w z.1) (by exact_mod_cast hm : (0:ℝ) < m)
    hp (fun z => (hw z.1).le) hc' hf
  refine le_trans (le_of_eq ?_) hs
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [he, ← mul_sum]
  ring

#print axioms atom_energy

end CollatzDeltaOne.Positive.Single.Steering
end
