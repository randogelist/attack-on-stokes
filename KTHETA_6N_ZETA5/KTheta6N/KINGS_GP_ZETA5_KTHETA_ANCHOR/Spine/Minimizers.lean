import Mathlib.Tactic.Choose
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Selection
import Mathlib.Data.Nat.Find

/-! BX14. Select the least denominator among all exact integer residual
minimizers. This includes zero residues and does not require irrationality. -/
namespace KThetaAnchor.Minimizers
open Anchor Lag
noncomputable section

def Best (B U V p q : ℤ) : Prop :=
  1 ≤ q ∧ q ≤ B ∧
  (∀ a b : ℤ, 1 ≤ b → b ≤ B → |q*U-p*V| ≤ |b*U-a*V|) ∧
  ∀ a b : ℤ, 1 ≤ b → b ≤ B → |b*U-a*V| ≤ |q*U-p*V| → q ≤ b

/-- Two well-ordering arguments over natural numbers. -/
theorem exists_best {B : ℤ} (hb : 1 ≤ B) (U V : ℤ) : ∃ p q, Best B U V p q := by
  classical
  let R := fun k : ℕ => ∃ a b : ℤ, 1 ≤ b ∧ b ≤ B ∧ (k : ℤ) = |b*U-a*V|
  have hr : ∃ k, R k := by
    refine ⟨(|1*U-0*V|).toNat,0,1,le_rfl,hb,?_⟩
    exact Int.toNat_of_nonneg (abs_nonneg _)
  let m := Nat.find hr
  have least (a b : ℤ) (h : 1 ≤ b) (h' : b ≤ B) : (m : ℤ) ≤ |b*U-a*V| := by
    have e : ((|b*U-a*V|).toNat : ℤ) = |b*U-a*V| := Int.toNat_of_nonneg (abs_nonneg _)
    have hle : m ≤ (|b*U-a*V|).toNat := Nat.find_min' hr ⟨a,b,h,h',e⟩
    omega
  let Q := fun k : ℕ => ∃ a : ℤ, 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ B ∧ (m : ℤ) = |(k : ℤ)*U-a*V|
  have hq : ∃ k, Q k := by
    obtain ⟨a,b,h,h',e⟩ := Nat.find_spec hr
    refine ⟨b.toNat,a,by omega,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ b)]
    exact e
  obtain ⟨p,h,h',e⟩ := Nat.find_spec hq
  refine ⟨p,(Nat.find hq : ℤ),h,h',?_,?_⟩
  · intro a b hb' hB
    exact e.ge.trans (least a b hb' hB)
  · intro a b hb' hB hl
    have he := le_antisymm (least a b hb' hB) (hl.trans e.ge)
    have hle : Nat.find hq ≤ b.toNat := by
      apply Nat.find_min' hq
      refine ⟨a,by omega,by omega,?_⟩
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ b)]
      exact he
    omega

private theorem scale_error (U V a b : ℤ) (hv : 0 < V) :
    (V : ℝ) * |(b : ℝ) * ((U : ℝ)/V) - a| = (↑|b*U-a*V| : ℝ) := by
  have hv' : (0 : ℝ) < V := by exact_mod_cast hv
  have he : (V : ℝ) * ((b : ℝ) * ((U : ℝ)/V) - a) = ((b*U-a*V : ℤ) : ℝ) := by
    push_cast
    field_simp
    <;> ring
  rw [Int.cast_abs, ← he, abs_mul, abs_of_pos hv']

theorem attained {B U V p q : ℤ} (h : Best B U V p q) (hv : 0 < V) :
    (B : ℝ) * |(q : ℝ)*((U : ℝ)/V)-p| = score B ((U : ℝ)/V) := by
  refine le_antisymm ?_ (Stability.error_bound p q h.1 h.2.1 _)
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B from h.1.trans h.2.1)
  have hv' : (0 : ℝ) < V := by exact_mod_cast hv
  apply le_csInf
  · exact ⟨_,p,q,h.1,h.2.1,rfl⟩
  · rintro _ ⟨a,b,hb',hB,rfl⟩
    apply mul_le_mul_of_nonneg_left _ hb.le
    apply (mul_le_mul_iff_right₀ hv').mp
    rw [scale_error U V p q hv, scale_error U V a b hv]
    exact_mod_cast h.2.2.1 a b hb' hB

theorem no_equal_drop {B U V p q a b : ℤ} (h : Best B U V p q)
    (hb : 1 ≤ b) (hdrop : b < q) : a*q-p*b ≠ 0 := by
  intro he
  have hq : 0 < q := h.1
  have e : q * |b*U-a*V| = b * |q*U-p*V| := by
    have eq : q * (b*U-a*V) = b * (q*U-p*V) := by linear_combination -V * he
    have hh := congrArg (fun z : ℤ => |z|) eq
    simpa only [abs_mul, abs_of_pos hq, abs_of_pos (show 0 < b from hb)] using hh
  have hl : |b*U-a*V| ≤ |q*U-p*V| :=
    (mul_le_mul_iff_right₀ hq).mp (e.le.trans (mul_le_mul_of_nonneg_right hdrop.le (abs_nonneg _)))
  exact hdrop.not_ge (h.2.2.2 a b hb (hdrop.le.trans h.2.1) hl)

theorem select (U V : ℕ → ℤ) (hv : ∀ j, 0 < V j) :
    ∃ s : Selection, (∀ j, Best (cap j) (U j) (V j) (s.p j) (s.q j)) ∧
      (∀ j, |err s (Stability.ratio U V j) j| = score (cap j) (Stability.ratio U V j)) ∧
      DistinctOnDrop s := by
  choose p q h using fun j => exists_best (cap_ge_one j) (U j) (V j)
  let s : Selection := ⟨p,q,fun j => (h j).1,fun j => (h j).2.1⟩
  refine ⟨s,h,?_,?_⟩
  · intro j
    have hb : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
    rw [err, abs_mul, abs_of_pos hb]
    exact attained (h j) (hv j)
  · intro j hd
    exact no_equal_drop (a := p (j+1)) (h j) (h (j+1)).1 hd

end
end KThetaAnchor.Minimizers
