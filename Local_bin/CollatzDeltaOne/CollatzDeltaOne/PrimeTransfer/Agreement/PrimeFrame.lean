import CollatzDeltaOne.Positive.Trimmed.Check
import CollatzDeltaOne.PrimeTransfer.Improved

/-! A finite Bessel bound for divisibility by pairwise coprime moduli.
Every count is on the inclusive interval from 1 to X. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Agreement
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

def col (q n : ℕ) : ℝ := if q ∣ n then q else 0
def axis (q n : ℕ) : ℝ := col q n - 1
def dot (X : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ n ∈ Icc 1 X, f n * g n
def weight (q : ℕ) : ℝ := ((q : ℝ) - 1)⁻¹
def mass (Q : Finset ℕ) : ℝ := ∑ q ∈ Q, weight q
def grid (X : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ q ∈ Q, 1 < q ∧ q ∣ X) ∧
  (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Nat.Coprime p q)

theorem col_sum {q X : ℕ} (hq : 0 < q) (hx : q ∣ X) :
    ∑ n ∈ Icc 1 X, col q n = (X : ℝ) := by
  have he : ((Icc 1 X).filter (fun n => q ∣ n)) =
      (Icc 1 (X/q)).image (fun i => q*i) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hn, hu⟩, i, rfl⟩
      refine ⟨i, ⟨?_, (Nat.le_div_iff_mul_le hq).mpr (by rwa [mul_comm])⟩, rfl⟩
      by_contra! h
      rw [show i = 0 by omega, mul_zero] at hn
      omega
    · rintro ⟨i, ⟨hi, hu⟩, rfl⟩
      have h := (Nat.le_div_iff_mul_le hq).mp hu
      exact ⟨⟨Nat.mul_pos hq hi, by rwa [mul_comm]⟩, dvd_mul_right _ _⟩
  simp only [col, ← sum_filter, he, sum_const, nsmul_eq_mul]
  rw [card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hq hab),
    Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast Nat.div_mul_cancel hx

theorem axis_sum {q X : ℕ} (hq : 0 < q) (hx : q ∣ X) :
    ∑ n ∈ Icc 1 X, axis q n = 0 := by
  simp [axis, sum_sub_distrib, col_sum hq hx, Nat.card_Icc]

theorem axis_cross {p q X : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : p ∣ X) (hy : q ∣ X) (hc : Nat.Coprime p q) :
    dot X (axis p) (axis q) = 0 := by
  have he (n : ℕ) : axis p n * axis q n = col (p*q) n - col p n - axis q n := by
    have hh : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    unfold axis col
    simp only [hh]
    by_cases h : p ∣ n <;> by_cases k : q ∣ n <;> simp [h,k] <;> ring
  simp only [dot, he, sum_sub_distrib, col_sum (Nat.mul_pos hp hq)
    (hc.mul_dvd_of_dvd_of_dvd hx hy), col_sum hp hx, axis_sum hq hy, sub_self]

theorem axis_diag {q X : ℕ} (hq : 0 < q) (hx : q ∣ X) :
    dot X (axis q) (axis q) = (X : ℝ) * ((q:ℝ)-1) := by
  have he (n : ℕ) : axis q n * axis q n = col q n * ((q:ℝ)-1) - axis q n := by
    unfold axis col
    split <;> ring
  simp only [dot, he, sum_sub_distrib, ← sum_mul, col_sum hq hx, axis_sum hq hx, sub_zero]

def fit (Q : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) :=
  ∑ q ∈ Q, c q * axis q n

lemma dot_fit (X : ℕ) (Q : Finset ℕ) (f c : ℕ → ℝ) :
    dot X f (fit Q c) = ∑ q ∈ Q, c q * dot X f (axis q) := by
  simp only [dot, fit, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro n _
  ring

lemma fit_axis {X : ℕ} {Q : Finset ℕ} (hg : grid X Q) (c : ℕ → ℝ) {q : ℕ}
    (h : q ∈ Q) : dot X (fit Q c) (axis q) = c q * (X * ((q:ℝ)-1)) := by
  have hc : dot X (fit Q c) (axis q) = dot X (axis q) (fit Q c) := by
    simp only [dot, mul_comm]
  obtain ⟨ha,hb⟩ := hg.1 q h
  have hp : 0 < q := by omega
  rw [hc, dot_fit, sum_eq_single_of_mem q h, axis_diag hp hb]
  intro p h' ne
  obtain ⟨hr,hs⟩ := hg.1 p h'
  rw [axis_cross hp (by omega : 0 < p) hb hs (hg.2 q h p h' ne.symm), mul_zero]

theorem bessel {X : ℕ} {Q : Finset ℕ} (hg : grid X Q)
    (f a : ℕ → ℝ) (ha : ∀ q ∈ Q, dot X f (axis q) = X * a q) :
    (X : ℝ) * ∑ q ∈ Q, weight q * (a q)^2 ≤ dot X f f := by
  let c (q : ℕ) := weight q * a q
  have eq : dot X (fit Q c) (fit Q c) = dot X f (fit Q c) := by
    rw [dot_fit, dot_fit X Q f]
    apply sum_congr rfl
    intro q h
    have hq : (1:ℝ) < q := by exact_mod_cast (hg.1 q h).1
    rw [fit_axis hg c h, ha q h]
    unfold c weight
    field_simp
  have le : dot X f (fit Q c) ≤ dot X f f := by
    have h : 0 ≤ dot X f f - 2 * dot X f (fit Q c) + dot X (fit Q c) (fit Q c) := by
      unfold dot
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_nonneg fun n _ => by nlinarith only [sq_nonneg (f n - fit Q c n)]
    rw [eq] at h
    linarith
  refine le_trans (le_of_eq ?_) le
  rw [dot_fit, mul_sum]
  apply sum_congr rfl
  intro q h
  rw [ha q h]
  dsimp [c]
  ring

#print axioms bessel
end CollatzDeltaOne.PrimeTransfer.Agreement
end
