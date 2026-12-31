import CollatzDeltaOne.Monks.OneCX.main
import CollatzMonks.R4.main
import CollatzDeltaOne.PrimeTransfer.Component.OrdinaryGap

/-!
The normalized R4 product and the natural density of the basin of 1.
The analytic starting point is Positive.Trimmed.main. The only open
input of main is smallness of the normalized R4 product.
-/
noncomputable section
namespace CollatzMonks.PositiveDensity
open Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

def ratio (N : ℕ) : ℝ := (A N : ℝ) / N

theorem ratio_eq (N : ℕ) : ratio N = CollatzDeltaOne.share N := by
  rw [ratio, R3.count_eq] <;> rfl

/-- Both convergence and strict positivity come from the same checked theorem. -/
theorem anchor :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Tendsto ratio atTop (𝓝 δ) := by
  obtain ⟨δ,hp,hu,ht⟩ := CollatzDeltaOne.Positive.Trimmed.main
  refine ⟨δ,hp,hu,?_⟩
  rw [show ratio = CollatzDeltaOne.share from funext ratio_eq]
  exact ht

theorem nonvanishing : R3.Nonvanishing :=
  R3.nonvanishing_of_native CollatzDeltaOne.Positive.Trimmed.main

private lemma hit_iff (n : ℕ) : Hit n ↔ CollatzDensity.OrdinaryTerminates n := by
  simp only [Hit, CollatzDensity.OrdinaryTerminates, R3.orbit_eq]

private lemma add_one (n : ℕ) :
    A (n+1) = A n + (if Hit (n+1) then 1 else 0) := by
  unfold A
  simp only [Finset.card_filter, Finset.sum_range_succ]

private lemma add_pair (n : ℕ) :
    A (2*(n+1)) = A (2*n) + (if Hit (P n) then 1 else 0) +
      (if Hit (n+1) then 1 else 0) := by
  have ho : Hit (2*n+1) ↔ Hit (P n) :=
    (hit_iff _).trans ((CollatzDeltaOne.Monks.odd_outcome n).trans (hit_iff _).symm)
  have he : Hit (2*n+1+1) ↔ Hit (n+1) := by
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    exact (hit_iff _).trans
      ((CollatzDeltaOne.Monks.double_outcome (n+1)).trans (hit_iff _).symm)
  rw [show 2*(n+1) = 2*n+1+1 by omega, add_one (2*n+1), add_one (2*n)]
  simp only [ho,he]

/-- Every deadline dominates the true number of progression failures.
A sufficiently late deadline attains that lower bound on each finite prefix. -/
theorem parity (N : ℕ) :
    (∀ T : ℕ, N + A N ≤ A (2*N) + B T N) ∧
    ∃ t : ℕ, ∀ T ≥ t, N + A N = A (2*N) + B T N := by
  induction N with
  | zero =>
    exact ⟨fun T => by simp [B], 0, fun T _ => by simp [B]⟩
  | succ n ih =>
    obtain ⟨hl,t,ht⟩ := ih
    rw [add_pair n, add_one n]
    by_cases h : Hit (P n)
    · rw [if_pos h]
      constructor
      · intro T
        have h1 := hl T
        have h2 : B T n ≤ B T (n+1) := B_mono T (Nat.le_succ n)
        omega
      obtain ⟨u,hu⟩ := h
      refine ⟨t+u,?_⟩
      intro T hT
      have ha : (List.range (T+1)).any (fun j => decide (C^[j] (P n) = 1)) = true :=
        List.any_eq_true.mpr ⟨u, List.mem_range.mpr (by omega), decide_eq_true hu⟩
      have hm : missed T n = false := by unfold missed; rw [ha] <;> rfl
      have hb : B T (n+1) = B T n := by
        change B T n + (if missed T n then 1 else 0) = B T n
        simp [hm]
      have h1 := ht T (by omega)
      omega
    · rw [if_neg h]
      constructor
      · intro T
        have h1 := hl T
        have h2 := B_step T n h
        omega
      refine ⟨t,?_⟩
      intro T hT
      have h1 := ht T hT
      have h2 := B_step T n h
      omega

/-- The factor A is an eventual count, so this is not a finite decision test. -/
def product (N T : ℕ) : ℝ := ratio N ^ 2 * ((B T N : ℝ) / N)

def lowerProduct (N : ℕ) : ℝ :=
  ratio N ^ 2 * (1 + ratio N - 2 * ratio (2*N))

private lemma count_identity {N : ℕ} (hN : 0 < N) (T : ℕ) :
    product N T - lowerProduct N =
      ratio N ^ 2 * (((A (2*N) : ℝ) + B T N - ((N:ℝ) + A N)) / N) := by
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold product lowerProduct ratio
  rw [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  <;> ring

theorem minimum_product {N : ℕ} (hN : 0 < N) :
    (∀ T : ℕ, lowerProduct N ≤ product N T) ∧
    ∃ t : ℕ, ∀ T ≥ t, lowerProduct N = product N T := by
  obtain ⟨hl,t,ht⟩ := parity N
  constructor
  · intro T
    have hc : (N:ℝ) + A N ≤ (A (2*N):ℝ) + B T N := by exact_mod_cast hl T
    rw [← sub_nonneg, count_identity hN]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg _))
  refine ⟨t,?_⟩
  intro T hT
  have hc : (N:ℝ) + A N = (A (2*N):ℝ) + B T N := by exact_mod_cast ht T hT
  symm
  rw [← sub_eq_zero, count_identity hN, hc, sub_self, zero_div, mul_zero]

/-- Existence of the natural density determines the limiting minimum. -/
theorem product_limit {δ : ℝ} (ht : Tendsto ratio atTop (𝓝 δ)) :
    Tendsto lowerProduct atTop (𝓝 (δ^2 * (1-δ))) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    change k ≤ 2*n
    omega
  have h2 : Tendsto (fun n => ratio (2*n)) atTop (𝓝 δ) := ht.comp hd
  have h1 : Tendsto (fun n => 1 + ratio n) atTop (𝓝 (1+δ)) :=
    tendsto_const_nhds.add ht
  have h3 : Tendsto (fun n => 2 * ratio (2*n)) atTop (𝓝 (2*δ)) :=
    tendsto_const_nhds.mul h2
  rw [show (1:ℝ) - δ = 1+δ-2*δ by ring]
  exact (ht.pow 2).mul (h1.sub h3)

/-- The open arithmetic estimate. No rate of decay is prescribed. -/
def SmallProduct : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ N ≥ L, ∃ T : ℕ, product N T < ε

/-- Strict positivity rules out the zero root. No lower bound on its size
is needed. No R4 power estimate or OneCX arithmetic premise is used. -/
theorem main (hs : SmallProduct) : CollatzDensity.OrdinaryCollatz := by
  obtain ⟨δ,hp,hu,ht⟩ := anchor
  have he : δ = 1 := by
    by_contra hn
    have hg : 0 < δ^2 * (1-δ) :=
      mul_pos (pow_pos hp _) (sub_pos.mpr (lt_of_le_of_ne hu hn))
    obtain ⟨L,hL⟩ := eventually_atTop.1
      ((tendsto_order.mp (product_limit ht)).1 _ (half_lt_self hg))
    obtain ⟨N,hN,T,hT⟩ := hs _ (half_pos hg) (L+1)
    have hl := (minimum_product (N := N) (by omega)).1 T
    exact (hL N (by omega)).not_ge (hl.trans hT.le)
  subst δ
  apply CollatzDeltaOne.PrimeTransfer.Component.ordinary_iff.mp
  rw [show CollatzDeltaOne.share = ratio from (funext ratio_eq).symm]
  exact ht

theorem small_iff : SmallProduct ↔ CollatzDensity.OrdinaryCollatz := by
  refine ⟨main,?_⟩
  intro hc ε hε L
  have h : Collatz := fun n hn => (hit_iff n).mpr (hc n hn)
  obtain ⟨t,ht⟩ := R4.zero_deadline h (L+1)
  exact ⟨L+1,Nat.le_succ _,t,by simpa [product,ht t le_rfl] using hε⟩

theorem oneCX_iff : CollatzDeltaOne.Monks.CX_arith ↔ SmallProduct :=
  CollatzDeltaOne.Monks.OneCX.arith_iff_collatz.trans small_iff.symm

theorem r4_iff : R4.Relaxed ↔ SmallProduct := by
  have h : Collatz ↔ CollatzDensity.OrdinaryCollatz :=
    ⟨fun hc n hn => (hit_iff n).mp (hc n hn),
     fun hc n hn => (hit_iff n).mpr (hc n hn)⟩
  have hr : R4.Relaxed ↔ Collatz :=
    ⟨R4.main nonvanishing, fun hc => R4.relax (R4.power_of_collatz hc)⟩
  exact hr.trans (h.trans small_iff.symm)

#print axioms anchor
#print axioms parity
#print axioms minimum_product
#print axioms product_limit
#print axioms main
#print axioms small_iff
#print axioms oneCX_iff
#print axioms r4_iff
end CollatzMonks.PositiveDensity
end
