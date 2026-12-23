import M149.Search
import ProductTransfer
import KTheta6N.Spine.PNTA_Consequences
import Statements

-- Adapted from randogelist/attack-on-stokes at 70d93ae3eadebcfaa35076f32ce60d81d31e1015.
set_option maxHeartbeats 4000000

-- Adapted from Reverse.lean

/-!
M149, reverse implication. Iteration of the discrete comparisons forces
a square-root saving in the integrated prime deficit from a qualitative
main term. The signed Landau transfer then uses the project theorem on
cyclotomic products. No rate of convergence is assumed in the main term.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace M149
open Filter Finset Real NativeGRHCyclotomic

def QualitativeLower : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ c : ℝ, c < (q : ℝ) / (2 * q.totient) →
    ∀ᶠ t : ℕ in atTop, c * (t : ℝ)^2 ≤ Real.log (U q t : ℝ)

theorem pos_U (q t : ℕ) : 0 < U q t := by
  unfold U
  exact Finset.prod_pos fun _ _ => pow_pos (Nat.succ_pos _) _

theorem log_U (q t : ℕ) :
    Real.log (U q t : ℝ) =
    ∑ j ∈ (Finset.Icc 1 t).filter (fun j => Nat.Prime (q * j + 1)),
      ((t : ℝ) - j) * Real.log ((q * j + 1 : ℕ) : ℝ) := by
  unfold U
  rw [Nat.cast_prod, Real.log_prod (fun j _ => by positivity)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (Finset.mem_Icc.mp
    (Finset.mem_filter.mp hj).1).2]

theorem log_U_mono (q : ℕ) : Monotone fun t => Real.log (U q t : ℝ) := by
  intro t u htu
  dsimp only
  rw [log_U, log_U]
  calc
    _ ≤ ∑ j ∈ (Finset.Icc 1 t).filter (fun j => Nat.Prime (q * j + 1)),
        ((u : ℝ) - j) * Real.log ((q * j + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast htu) le_rfl) (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        exact ⟨⟨hj.1.1, hj.1.2.trans htu⟩, hj.2⟩
      · intro j hj _
        have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj')) (Real.log_natCast_nonneg _)

def loss (q : ℕ) : ℝ := 16 * ((q : ℝ) + 2)

def lowerShape (q t : ℕ) : ℝ := (t : ℝ)^2 - loss q * t * √(t : ℝ)

theorem next_cut {q t : ℕ} (ht : loss q < √(t : ℝ)) :
    ∃ n : ℕ, (q + n) % 2 = 0 ∧ n * (n + q) ≤ t ∧ t < 2*n^2 ∧
      4 * lowerShape q t ≤ lowerShape q (2*n^2) := by
  let x := √(t : ℝ)
  let a := (q : ℝ) + 2
  let j := ⌊x⌋₊
  let n := j - q - j % 2
  have hx : 16 * a < x := ht
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x^2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hj : (j : ℝ) ≤ x := Nat.floor_le hx0
  have hj' : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hq : q+1 ≤ j := by
    have hh : (q : ℝ) + 1 ≤ j := by unfold a at hx; linarith
    exact_mod_cast hh
  have hn : n + q ≤ j := by unfold n; omega
  have hn1 : j ≤ n + q + 1 := by unfold n; omega
  have hu : (n : ℝ) + q ≤ x := le_trans (by exact_mod_cast hn) hj
  have hl : x ≤ (n : ℝ) + a := by
    have h : (j : ℝ) ≤ n + (q : ℝ) + 1 := by exact_mod_cast hn1
    unfold a
    linarith
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn2 : (n : ℝ)^2 ≤ t := (pow_le_pow_left₀ hn0 (by linarith : (n : ℝ) ≤ x) 2).trans_eq hx2
  refine ⟨n, by unfold n; omega, ?_, ?_, ?_⟩
  · have h : (n : ℝ) * (n + (q : ℝ)) ≤ t :=
      (mul_le_mul (by linarith : (n : ℝ) ≤ x) hu (by positivity) hx0).trans_eq (by rw [← sq, hx2])
    exact_mod_cast h
  · have h : (t : ℝ) < 2 * (n : ℝ)^2 := by
      have h' := pow_le_pow_left₀ hx0 (by linarith : x ≤ 5/4 * (n : ℝ)) 2
      nlinarith only [h', hx2, sq_pos_of_pos (by unfold a at hx hl; linarith : 0 < (n : ℝ))]
    exact_mod_cast h
  · have hgap : (t : ℝ) - (n : ℝ)^2 ≤ a * (2*x) := by
      calc
        _ = (x - n) * (x + n) := by nlinarith only [hx2]
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by unfold a; positivity)
    have h4 : (t : ℝ)^2 - (n : ℝ)^4 ≤ a * (2*x) * (2*t) := by
      calc
        _ = ((t : ℝ) - (n : ℝ)^2) * (t + (n : ℝ)^2) := by ring
        _ ≤ _ := mul_le_mul hgap (by linarith) (by positivity) (by unfold a; positivity)
    have hs : √(2 * (n : ℝ)^2) ≤ 3/2 * x := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith only [hx2, hn2, Nat.cast_nonneg (α := ℝ) t]⟩
    have hs' := mul_le_mul_of_nonneg_left
      (mul_le_mul hn2 hs (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      (show 0 ≤ a by unfold a; positivity)
    unfold lowerShape
    push_cast
    change 4 * ((t : ℝ)^2 - (16*a) * t * x) ≤
      (2 * (n : ℝ)^2)^2 - (16*a) * (2 * (n : ℝ)^2) * √(2 * (n : ℝ)^2)
    linarith only [h4, hs']

theorem lower_of_eventual (h : Comparisons) (q : ℕ) (hq : 2 ≤ q) (c : ℝ)
    (hc : 0 ≤ c) (hb : ∀ᶠ t : ℕ in atTop, c * (t : ℝ)^2 ≤ Real.log (U q t : ℝ))
    (t : ℕ) : c * lowerShape q t ≤ Real.log (U q t : ℝ) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hb
  suffices ∀ k t : ℕ, T ≤ t + k → c * lowerShape q t ≤ Real.log (U q t : ℝ) from
    this T t (by omega)
  intro k
  induction k with
  | zero =>
    intro t ht
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) (hT t (by omega))
    exact sub_le_self _ (by unfold loss; positivity)
  | succ k ih =>
    intro t ht
    by_cases hsmall : √(t : ℝ) ≤ loss q
    · have h0 : lowerShape q t ≤ 0 := by
        unfold lowerShape
        have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
        have h1 := mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg (t : ℝ))
        have h2 := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ loss q * √(t : ℝ) by
          nlinarith only [hsq, h1]) (Nat.cast_nonneg (α := ℝ) t)
        linarith only [h2]
      exact (mul_nonpos_of_nonneg_of_nonpos hc h0).trans (Real.log_natCast_nonneg _)
    obtain ⟨n,hpar,hbelow,habove,hsh⟩ := next_cut (lt_of_not_ge hsmall)
    have hn := ih (2*n^2) (by omega)
    have hlog := Real.log_le_log (by exact_mod_cast pos_U q (2*n^2) :
        (0 : ℝ) < U q (2*n^2))
      (Nat.cast_le.mpr (h q n ⟨hq,hpar⟩) : (A q n : ℝ) ≤ B q n)
    unfold B at hlog
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hm : Real.log (U q (n*(n+q)) : ℝ) ≤ Real.log (U q t : ℝ) := log_U_mono q hbelow
    linarith only [hm, hn, hlog, mul_le_mul_of_nonneg_left hsh hc]

theorem lower_of_comparisons (h : Comparisons) (pnt : QualitativeLower)
    (q : ℕ) (hq : 2 ≤ q) (t : ℕ) :
    (q : ℝ) / (2 * q.totient) * lowerShape q t ≤ Real.log (U q t : ℝ) := by
  by_contra! hbad
  have hnon := Real.log_natCast_nonneg (U q t)
  have hc : 0 ≤ (q : ℝ) / (2 * q.totient) := by positivity
  have hs : 0 < lowerShape q t := by
    by_contra! hn
    exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos hc hn).trans hnon)) hbad
  obtain ⟨c,hc1,hc2⟩ := exists_between ((div_lt_iff₀ hs).mpr hbad)
  exact (not_lt_of_ge (lower_of_eventual h q hq c
    (le_trans (div_nonneg hnon hs.le) hc1.le) (pnt q hq c hc2) t)) ((div_lt_iff₀ hs).mp hc1)

/-- Keep the prime terms among the cyclotomic von Mangoldt factors. -/
theorem U_le_product (q t N : ℕ) (hq : 2 ≤ q) (ht : q * t + 1 ≤ N) :
    (q : ℝ) * Real.log (U q t : ℝ) ≤ Real.log (product q N) := by
  let S := (Finset.Icc 1 t).filter (fun j => Nat.Prime (q * j + 1))
  let f := fun j : ℕ => q * j + 1
  let w := fun n : ℕ => ((N : ℝ) - n) *
        (if n % q = 1 % q then ArithmeticFunction.vonMangoldt n else 0)
  have hinj : Function.Injective f := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_right_cancel h)
  have hsub : S.image f ⊆ Finset.Icc 0 N := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.add_le_add_right
      (Nat.mul_le_mul_left q hu) 1).trans ht⟩
  rw [log_product_eq_sum, log_U, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ S, w (f j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hp := (Finset.mem_filter.mp hj).2
      have he : (q*j+1) % q = 1 % q := by rw [Nat.add_mod]; simp
      have ht' : (q : ℝ) * t + 1 ≤ N := by exact_mod_cast ht
      unfold w f
      rw [if_pos he, ArithmeticFunction.vonMangoldt_apply_prime hp, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
      push_cast
      linarith only [ht']
    _ = ∑ n ∈ S.image f, w n := (Finset.sum_image hinj.injOn).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      have hN := (Finset.mem_Icc.mp hi).2
      refine mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) ?_
      split
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl

theorem product_lower_of_comparisons (h : Comparisons) (pnt : QualitativeLower)
    (q : ℕ) (hq : 2 ≤ q) (β : ℝ) (hβ : 1/2 ≤ β) : ProductLower q β := by
  refine ⟨(q : ℝ) + (q : ℝ)^2 / (2 * q.totient) * loss q, by unfold loss; positivity, ?_⟩
  intro N hN
  let t := (N-1) / q
  have hq0 : 0 < q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hφ0 : 0 < (q.totient : ℝ) := by linarith
  have hcut : q*t + 1 ≤ N := by
    have hs := Nat.mul_div_le (N-1) q
    unfold t
    omega
  have hqt : (q : ℝ) * t ≤ N := by exact_mod_cast (show q*t ≤ N by omega)
  have htN : (t : ℝ) ≤ N := le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hq1) hqt
  have hround : (N : ℝ) ≤ (q : ℝ) * t + q := by
    have hm := Nat.mod_add_div (N-1) q
    have hr := Nat.mod_lt (N-1) hq0
    exact_mod_cast (show N ≤ q*t + q by unfold t; omega)
  have hsq : (N : ℝ)^2 - ((q : ℝ) * t)^2 ≤ (q : ℝ) * (2*N) := by
    calc
      _ = ((N : ℝ) - q*t) * (N + (q : ℝ)*t) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hrd : ((N : ℝ)^2 - 1) / (2 * q.totient) ≤
      ((q : ℝ)*t)^2 / (2 * q.totient) + (q : ℝ)*N := by
    rw [div_le_iff₀ (by positivity : 0 < 2*(q.totient : ℝ)), add_mul,
      div_mul_cancel₀ _ (by positivity : 2*(q.totient : ℝ) ≠ 0)]
    linarith only [hsq, mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ (q : ℝ)*N)]
  have hsqrt : (N : ℝ) * √(N : ℝ) ≤ (N : ℝ)^(1+β) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add (by linarith : 0 < (N : ℝ)), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hβ) (by positivity)
  have hp : (N : ℝ) ≤ (N : ℝ)^(1+β) :=
    (le_mul_of_one_le_right (by positivity) (by simpa using Real.sqrt_le_sqrt hN1)).trans hsqrt
  have hcost : (t : ℝ)*√(t : ℝ) ≤ (N : ℝ)^(1+β) := le_trans
    (mul_le_mul htN (Real.sqrt_le_sqrt htN) (Real.sqrt_nonneg _) (by positivity)) hsqrt
  have hprod := U_le_product q t N hq hcut
  have hl := mul_le_mul_of_nonneg_left (lower_of_comparisons h pnt q hq t)
    (Nat.cast_nonneg (α := ℝ) q)
  unfold lowerShape at hl
  have hc : ((q : ℝ)*t)^2 / (2 * q.totient) -
      (q : ℝ)^2 / (2 * q.totient) * loss q * t * √(t : ℝ) ≤ Real.log (product q N) := by
    refine le_trans (le_of_eq ?_) (hl.trans hprod)
    ring
  have hcost' := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ (q : ℝ)^2 / (2 * q.totient) * loss q by unfold loss; positivity)
  have hall := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) q)
  linarith only [hall, hc, hrd, hcost']

theorem dirichlet_of_comparisons (h : Comparisons) (pnt : QualitativeLower) :
    CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply NativeGRHAmend.nativeGRH_of_cofinalProductLower
  intro b
  let j := max b 3
  have hj : 3 ≤ j := le_max_right _ _
  have hf : 2 ≤ j.factorial := by
    have h' := Nat.factorial_le (show 2 ≤ j by omega)
    exact le_trans (by decide : 2 ≤ Nat.factorial 2) h'
  exact ⟨j, le_max_left _ _, hj, product_lower_of_comparisons h pnt _ hf _
    (le_add_of_nonneg_right (by positivity))⟩


end M149
end

-- Adapted from FromTheta.lean

/-!
Derive the qualitative lower bound for M149's smoothed prime product
from the ordinary one-sided PNT for the class 1. No power saving or
effective convergence threshold is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace M149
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


end M149
end

-- Adapted from PrimeLimit.lean

/-!
The AP prime number theorem for ordinary primes supplies the qualitative
asymptotic. The rate needed for the zero criterion comes from the M149 tests.
-/
set_option autoImplicit false

namespace M149
open Finset Filter Asymptotics NativePrimeProbe

theorem theta_lower : ThetaLower := by
  intro q hq c hc
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have he : (fun x : ℝ => classTheta q x) ~[atTop]
      (fun x : ℝ => x / (q.totient : ℝ)) := by
    have H := chebyshev_asymptotic_pnt (q := q) (a := 1)
      (by omega) (Nat.coprime_one_left _) (by omega)
    have heq : (fun x : ℝ => classTheta q x) =
        (fun x : ℝ => ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime,
          if p % q = 1 then Real.log p else 0) := by
      funext x
      have hi : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext; simp
      rw [classTheta, hi, sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [primeWeight, Nat.mod_eq_of_lt (by omega : 1 < q), ite_and]
    rw [heq]
    exact H
  have hlim : Tendsto (fun x : ℝ => classTheta q x / (x / (q.totient : ℝ)))
      atTop (nhds 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp he
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (div_pos hx hφ).ne'
  have hb : c * (q.totient : ℝ) < 1 := (lt_div_iff₀ hφ).mp hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (hlim.eventually (lt_mem_nhds hb)), eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have h := (lt_div_iff₀ (div_pos hn' hφ)).mp hn
  calc
    c * (n : ℝ) = c * q.totient * ((n : ℝ) / q.totient) := by field_simp
    _ ≤ _ := h.le


theorem dirichlet_of_nonhalting (h : Nonhalting) : DirichletLZerosOnLine := by
  have hz := dirichlet_of_comparisons_theta (comparisons_of_nonhalting h) theta_lower
  intro q _ χ s h0 h1 he
  exact hz q χ s ⟨he, h0, h1⟩

end M149

#print axioms M149.dirichlet_of_nonhalting
