import RHRed.GIGAGP.M149Proof.Reverse

/-!
Derive the qualitative lower bound for M149's smoothed prime product
from the ordinary one-sided PNT for the class 1. No power saving or
effective convergence threshold is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace GPArithmetic.M149
open Filter Finset Real NativePrimeProbe

def ThetaLower : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ c : ℝ, c < 1 / (q.totient : ℝ) →
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ classTheta q n

/-- All progression primes up to qt+1 occur once in the discrete slope. -/
theorem theta_slope (q t : ℕ) (hq : 2 ≤ q) :
    classTheta q (↑(q*t+1 : ℕ)) =
    ∑ j ∈ (Finset.Icc 1 t).filter (fun j => Nat.Prime (q*j+1)),
      Real.log ((q*j+1 : ℕ) : ℝ) := by
  let S := (Finset.Icc 1 t).filter (fun j => Nat.Prime (q*j+1))
  let f := fun j : ℕ => q*j+1
  have hq0 : 0 < q := by omega
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel h)
  have hsub : S.image f ⊆ Finset.Icc 0 (q*t+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.add_le_add_right
      (Nat.mul_le_mul_left q hu) 1⟩
  have hmem (i : ℕ) (hi : i ∈ Finset.Icc 0 (q*t+1)) (hp : i.Prime)
      (hm : i % q = 1 % q) : i ∈ S.image f := by
    have h1 := hp.two_le
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at hm
    have he : q*(i/q)+1 = i := by
      have hh := Nat.mod_add_div i q
      omega
    refine Finset.mem_image.mpr ⟨i/q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
      by rw [he]; exact hp⟩, he⟩
    · by_contra! h
      have hz : i/q = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      rw [hz, Nat.mul_zero] at he
      omega
    · have hhi := (Finset.mem_Icc.mp hi).2
      exact Nat.le_of_mul_le_mul_left (by omega : q*(i/q) ≤ q*t) hq0
  unfold classTheta
  rw [Nat.floor_natCast]
  calc
    _ = ∑ n ∈ S.image f, primeWeight q n := by
      symm
      refine Finset.sum_subset hsub fun i hi hnot => ?_
      unfold primeWeight
      exact if_neg fun hp => hnot (hmem i hi hp.1 hp.2)
    _ = ∑ j ∈ S, primeWeight q (f j) := Finset.sum_image hinj.injOn
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have he : (q*j+1) % q = 1 % q := by rw [Nat.add_mod]; simp
      exact if_pos ⟨(Finset.mem_filter.mp hj).2, he⟩

theorem log_U_succ (q t : ℕ) (hq : 2 ≤ q) :
    Real.log (U q (t + 1) : ℝ) =
    Real.log (U q t : ℝ) + classTheta q (↑(q*t+1 : ℕ)) := by
  rw [theta_slope q t hq, log_U, log_U, ← Finset.sum_add_distrib]
  let S := fun u : ℕ => (Finset.Icc 1 u).filter (fun j => Nat.Prime (q*j+1))
  have hs : S t ⊆ S (t+1) := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
  calc
    _ = ∑ j ∈ S t, (((t+1 : ℕ) : ℝ)-j)*Real.log ((q*j+1 : ℕ) : ℝ) := by
      symm
      refine Finset.sum_subset hs fun j hj hnot => ?_
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj hnot
      have he : j = t+1 := by
        by_contra hne
        exact hnot ⟨⟨hj.1.1, by omega⟩, hj.2⟩
      simp only [he, sub_self, zero_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_add, Nat.cast_one]
      ring

/-- Any lower constant below the main slope suffices. -/
theorem qualitative_of_theta (pnt : ThetaLower) : QualitativeLower := by
  intro q hq c hc
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hφ : 0 < (q.totient : ℝ) :=
    by exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have hlim : 2*c / (q : ℝ) < 1 / (q.totient : ℝ) := by
    rw [div_lt_div_iff₀ hq0 hφ]
    rw [lt_div_iff₀ (by positivity : 0 < 2 * (q.totient : ℝ))] at hc
    linarith
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hlim (by positivity : (0 : ℝ) < 1 / (q.totient : ℝ)))
  have hd0 := (max_lt_iff.mp hd).2
  have hdc := (div_lt_iff₀ hq0).mp (max_lt_iff.mp hd).1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (pnt q hq d hd')
  let D := d * q / 2
  let K := d * N + D
  have hk : 0 < D - c := by unfold D; linarith
  have hslope (t : ℕ) :
      2 * D * t - d * N ≤ classTheta q (↑(q*t+1 : ℕ)) := by
    have hu : 2 * D * t ≤ d * ((q*t+1 : ℕ) : ℝ) := by
      unfold D
      push_cast
      linarith
    by_cases h : N ≤ q*t+1
    · exact le_trans (sub_le_self _ (by positivity)) (hu.trans (hN _ h))
    have ht : ((q*t+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge h).le
    refine le_trans (sub_nonpos.mpr (hu.trans (mul_le_mul_of_nonneg_left ht hd0.le))) ?_
    unfold classTheta
    refine Finset.sum_nonneg fun n _ => ?_
    unfold primeWeight
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have hquad (t : ℕ) : D * (t : ℝ)^2 - K*t ≤ Real.log (U q t : ℝ) := by
    induction t with
    | zero =>
      simpa using Real.log_natCast_nonneg (U q 0)
    | succ t ih =>
      rw [log_U_succ q t hq, Nat.cast_succ]
      change D * (t : ℝ)^2 - (d*N+D)*t ≤ _ at ih
      unfold K
      linarith only [ih, hslope t]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (K / (D - c)))] with t ht
  have hkt := (div_le_iff₀ hk).mp ht
  linarith only [hquad t, mul_le_mul_of_nonneg_right hkt (Nat.cast_nonneg (α := ℝ) t)]

theorem dirichlet_of_comparisons_theta (h : Comparisons) (pnt : ThetaLower) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis :=
  dirichlet_of_comparisons h (qualitative_of_theta pnt)

#print axioms dirichlet_of_comparisons_theta

end GPArithmetic.M149
end
