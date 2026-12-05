import AttackOnCollatz.MinimumCoupling
import AttackOnCollatz.FiniteReindex

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- A single contracting prefix suffices: after the merge its minimum is
attained in the common tail. The second starting value only needs a
prefix above the same barrier. -/
theorem orbitMinimum_eq_of_one_finite_witness (n m j M a : ℕ)
    (hmerge : iterate j n = iterate j m)
    (hn : ∀ t < j, M < iterate t n)
    (hm : ∀ t < j, M < iterate t m)
    (ha : iterate a n ≤ M) :
    orbitMinimum n = orbitMinimum m := by
  have hmin : orbitMinimum n ≤ M := (orbitMinimum_le_iterate a n).trans ha
  have htail := orbitMinimum_eq_tail_of_barrier n j M hn hmin
  have hmmin : orbitMinimum m ≤ M := by
    calc
      orbitMinimum m ≤ orbitMinimum (iterate j m) := orbitMinimum_le_tail j m
      _ = orbitMinimum (iterate j n) := by rw [hmerge]
      _ = orbitMinimum n := htail.symm
      _ ≤ M := hmin
  exact orbitMinimum_eq_of_merge_of_barrier n m j M hmerge hn hm hmin hmmin

theorem mem_heavyResidues_iff (j n : ℕ) :
    n % (2 ^ (10 * j)) ∈ heavyResidues j ↔ 6 * j < oddCount (10 * j) n := by
  have hpos : 0 < (2 : ℕ) ^ (10 * j) := by positivity
  have hr := Nat.mod_lt n hpos
  have hmod : n ≡ n % (2 ^ (10 * j)) [MOD 2 ^ (10 * j)] := by
    change n % (2 ^ (10 * j)) = (n % (2 ^ (10 * j))) % (2 ^ (10 * j))
    rw [Nat.mod_mod]
  have hodd := oddCount_modEq (10 * j) hmod
  simp only [heavyResidues, Finset.mem_filter, Finset.mem_range, hr, true_and]
  rw [← hodd]

/-- A light prefix gives an explicit upper bound on the actual finite iterate. -/
theorem light_prefix_upper (j n X : ℕ) (hn : n ≤ X)
    (hlight : ¬ n % (2 ^ (10 * j)) ∈ heavyResidues j) :
    2 ^ (10 * j) * iterate (10 * j) n ≤
      3 ^ (6 * j) * (X + 2 ^ (10 * j)) := by
  have hodd : oddCount (10 * j) n ≤ 6 * j := by
    by_contra h
    exact hlight ((mem_heavyResidues_iff j n).mpr (by omega))
  have hpow : (3 : ℕ) ^ oddCount (10 * j) n ≤ 3 ^ (6 * j) :=
    Nat.pow_le_pow_of_le (by omega) hodd
  exact (iterate_upper (10 * j) n).trans
    (Nat.mul_le_mul hpow (Nat.add_le_add_right hn _))

/-- If the start is larger than B and the light-row scale inequality holds,
the long prefix descends below n/2^t. No second heavy-row test is needed. -/
theorem minimum_eq_of_good_row (X B t j n d : ℕ) (hn : n ≤ X) (hlarge : B < n)
    (hscale : 2 ^ t * (3 ^ (6 * j) * (X + 2 ^ (10 * j))) ≤
      2 ^ (10 * j) * B)
    (hlight : ¬ n % (2 ^ (10 * j)) ∈ heavyResidues j)
    (hmerge : balancedMerge t d n) :
    orbitMinimum n = orbitMinimum (n + d) := by
  let M := iterate (10 * j) n
  have hu : 2 ^ (10 * j) * M ≤ 3 ^ (6 * j) * (X + 2 ^ (10 * j)) :=
    light_prefix_upper j n X hn hlight
  have hprod : 2 ^ (10 * j) * (2 ^ t * M) ≤ 2 ^ (10 * j) * B := by
    calc
      _ = 2 ^ t * (2 ^ (10 * j) * M) := by ring
      _ ≤ 2 ^ t * (3 ^ (6 * j) * (X + 2 ^ (10 * j))) :=
        Nat.mul_le_mul_left _ hu
      _ ≤ _ := hscale
  have hM : 2 ^ t * M ≤ B := by
    by_contra hn'
    have hlt : B < 2 ^ t * M := by omega
    have hh := Nat.mul_lt_mul_of_pos_left hlt (by positivity : 0 < (2 : ℕ) ^ (10 * j))
    omega
  obtain ⟨a, hat, hae, _⟩ := hmerge
  have hprefix : ∀ b < a, 2 ^ b * M < n := by
    intro b hb
    have hp : (2 : ℕ) ^ b ≤ 2 ^ t :=
      Nat.pow_le_pow_of_le (by omega) (by omega)
    have hle := Nat.mul_le_mul_right M hp
    omega
  apply orbitMinimum_eq_of_one_finite_witness n (n + d) a M (10 * j) hae
  · exact fun b hb => prefix_above_of_scale n b M (hprefix b hb)
  · intro b hb
    exact prefix_above_of_scale (n + d) b M (by have := hprefix b hb; omega)
  · exact le_rfl

/-- The disagreement event has an explicit three-part upper cover. -/
theorem disagreement_indicator_le (hCoal : Coalescence2026)
    (X B t j n d : ℕ) (hn : n ≤ X) (hd : 0 < d)
    (hscale : 2 ^ t * (3 ^ (6 * j) * (X + 2 ^ (10 * j))) ≤ 2 ^ (10 * j) * B) :
    (if orbitMinimum n = orbitMinimum (n + d) then (0 : ℝ) else 1) ≤
      (if n ≤ B then 1 else 0) +
      (if n % (2 ^ (10 * j)) ∈ heavyResidues j then 1 else 0) +
      (if n % (2 ^ t) ∈ badCoalescenceResidues t d then 1 else 0) := by
  classical
  have hleft : (if orbitMinimum n = orbitMinimum (n + d) then (0 : ℝ) else 1) ≤ 1 := by
    split <;> norm_num
  have hS : 0 ≤ (if n ≤ B then (1 : ℝ) else 0) := by
    split <;> norm_num
  have hH : 0 ≤ (if n % (2 ^ (10 * j)) ∈ heavyResidues j then (1 : ℝ) else 0) := by
    split <;> norm_num
  have hC : 0 ≤ (if n % (2 ^ t) ∈ badCoalescenceResidues t d then (1 : ℝ) else 0) := by
    split <;> norm_num
  by_cases hsmall : n ≤ B
  · simp only [hsmall, if_true]
    linarith only [hleft, hH, hC]
  by_cases hheavy : n % (2 ^ (10 * j)) ∈ heavyResidues j
  · simp only [hsmall, hheavy, if_false, if_true]
    linarith only [hleft, hC]
  by_cases hbad : n % (2 ^ t) ∈ badCoalescenceResidues t d
  · simp only [hsmall, hheavy, hbad, if_false, if_true]
    linarith only [hleft]
  have hm : balancedMerge t d n := by
    by_contra hh
    exact hbad ((hCoal.periodic t d n hd).mp hh)
  have he := minimum_eq_of_good_row X B t j n d hn (by omega) hscale hheavy hm
  simp [hsmall, hheavy, hbad, he]

/-- Uniform prime means are monotone and linear. -/
theorem primeMean_mono (X : ℕ) (f g : ℕ → ℝ)
    (h : ∀ p ∈ primesUpTo X, f p ≤ g p) :
    primeMean X f ≤ primeMean X g := by
  unfold primeMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

theorem primeMean_add (X : ℕ) (f g : ℕ → ℝ) :
    primeMean X (fun p => f p + g p) = primeMean X f + primeMean X g := by
  simp [primeMean, Finset.sum_add_distrib, mul_add]

theorem primeMean_indicator_eq_fraction (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    primeMean X (fun p => if P p then (1 : ℝ) else 0) =
      (((primesUpTo X).filter P).card : ℝ) / ((primesUpTo X).card : ℝ) := by
  have hh : (∑ p ∈ primesUpTo X, if P p then (1 : ℝ) else 0) =
      (((primesUpTo X).filter P).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hp' : P p <;> simp [hp']
  unfold primeMean
  rw [hh, div_eq_mul_inv, mul_comm]

theorem smallPrimeMean_le (X B : ℕ) :
    primeMean X (fun p => if p ≤ B then (1 : ℝ) else 0) ≤
      (B : ℝ) / ((primesUpTo X).card : ℝ) := by
  rw [primeMean_indicator_eq_fraction]
  have hs : (primesUpTo X).filter (fun p => p ≤ B) ⊆ starts B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime := Finset.mem_filter.mp hp'.1
    have hstart := Finset.mem_Icc.mp hprime.1
    exact Finset.mem_Icc.mpr ⟨hstart.1, hp'.2⟩
  have hc : ((primesUpTo X).filter (fun p => p ≤ B)).card ≤ B := by
    simpa only [starts_card] using Finset.card_le_card hs
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def heavyFractionBound (j : ℕ) : ℝ :=
  (3 : ℝ) ^ (10 * j) / (2 : ℝ) ^ (6 * j + 1) / (2 : ℝ) ^ (10 * j)

theorem heavyFraction_le (j : ℕ) :
    ((heavyResidues j).card : ℝ) / (2 : ℝ) ^ (10 * j) ≤ heavyFractionBound j := by
  have hnat := heavyResidues_weighted_card j
  have hreal : ((heavyResidues j).card : ℝ) * (2 : ℝ) ^ (6 * j + 1) ≤
      (3 : ℝ) ^ (10 * j) := by exact_mod_cast hnat
  have hle : ((heavyResidues j).card : ℝ) ≤
      (3 : ℝ) ^ (10 * j) / (2 : ℝ) ^ (6 * j + 1) :=
    (le_div_iff₀ (by positivity)).2 hreal
  exact div_le_div_of_nonneg_right hle (by positivity)

def shiftError (X d : ℕ) : ℝ :=
  primeMean X (fun p => if orbitMinimum p = orbitMinimum (p + d) then 0 else 1)

theorem shiftError_le_cover (hCoal : Coalescence2026)
    (X B t j d : ℕ) (hd : 0 < d)
    (hscale : 2 ^ t * (3 ^ (6 * j) * (X + 2 ^ (10 * j))) ≤ 2 ^ (10 * j) * B) :
    shiftError X d ≤
      primeMean X (fun p => if p ≤ B then 1 else 0) +
      primeMean X (fun p => if p % (2 ^ (10 * j)) ∈ heavyResidues j then 1 else 0) +
      primeMean X (fun p => if p % (2 ^ t) ∈ badCoalescenceResidues t d then 1 else 0) := by
  classical
  unfold shiftError
  rw [← primeMean_add, ← primeMean_add]
  apply primeMean_mono
  intro p hp
  have hX := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  exact disagreement_indicator_le hCoal X B t j p d hX hd hscale

/-- Exact averaging over shifts, before applying any estimates. -/
theorem disagreement_eq_shiftAverage (X H : ℕ) :
    disagreement X H = (H : ℝ)⁻¹ * ∑ d ∈ starts H, shiftError X d := by
  classical
  unfold disagreement pairWeight shiftPairs shiftError primeMean
  have hc : ((primesUpTo X).product (starts H)).card =
      (primesUpTo X).card * (starts H).card :=
    Finset.card_product _ _
  rw [hc, starts_card, Nat.cast_mul]
  let w : ℝ := (((primesUpTo X).card : ℝ) * (H : ℝ))⁻¹
  let e : ℕ → ℕ → ℝ := fun p d =>
    if orbitMinimum p = orbitMinimum (p + d) then 0 else 1
  change (∑ z ∈ (primesUpTo X).product (starts H), w * e z.1 z.2) =
    (H : ℝ)⁻¹ * ∑ d ∈ starts H,
      ((primesUpTo X).card : ℝ)⁻¹ * ∑ p ∈ primesUpTo X, e p d
  have hs : (∑ z ∈ (primesUpTo X).product (starts H), w * e z.1 z.2) =
      ∑ d ∈ starts H, ∑ p ∈ primesUpTo X, w * e p d :=
    Finset.sum_product_right (primesUpTo X) (starts H) (fun z => w * e z.1 z.2)
  rw [hs]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro p hp
  dsimp [w]
  rw [mul_inv_rev]
  ring

theorem disagreement_le_of_row_bound (X H : ℕ) (hH : 0 < H) (E : ℝ)
    (h : ∀ d ∈ starts H, shiftError X d ≤ E) : disagreement X H ≤ E := by
  rw [disagreement_eq_shiftAverage]
  calc
    _ ≤ (H : ℝ)⁻¹ * ∑ d ∈ starts H, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
    _ = E := by
      rw [Finset.sum_const, starts_card, nsmul_eq_mul]
      have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hH)
      field_simp [hH']

/-- Integer-scale barrier. Choosing j=5u and t=u makes all scale comparisons
literal integer inequalities; no real logarithms enter the finite proof. -/
def scaleBarrier (X u : ℕ) : ℕ :=
  (X + 2 ^ (50 * u)) / 2 ^ u + 1

theorem scaleBarrier_mul (X u : ℕ) :
    X + 2 ^ (50 * u) ≤ 2 ^ u * scaleBarrier X u := by
  have hd := Nat.mod_add_div (X + 2 ^ (50 * u)) (2 ^ u)
  have hr := Nat.mod_lt (X + 2 ^ (50 * u)) (by positivity : 0 < (2 : ℕ) ^ u)
  unfold scaleBarrier
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem scale_coeff (u : ℕ) :
    2 ^ u * (2 ^ u * 3 ^ (6 * (5 * u))) ≤ 2 ^ (10 * (5 * u)) := by
  have hbase : (4 : ℕ) * 3 ^ 30 ≤ 2 ^ 50 := by norm_num
  have hp : ((4 : ℕ) * 3 ^ 30) ^ u ≤ ((2 : ℕ) ^ 50) ^ u :=
    pow_le_pow_left' hbase u
  have h4 : (4 : ℕ) ^ u = 2 ^ u * 2 ^ u := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  calc
    _ = ((4 : ℕ) * 3 ^ 30) ^ u := by
      rw [mul_pow, h4, ← pow_mul, show 6 * (5 * u) = 30 * u by omega]
      ring
    _ ≤ ((2 : ℕ) ^ 50) ^ u := hp
    _ = _ := by rw [← pow_mul, show 10 * (5 * u) = 50 * u by omega]

theorem scale_condition (X u : ℕ) :
    2 ^ u * (3 ^ (6 * (5 * u)) * (X + 2 ^ (10 * (5 * u)))) ≤
      2 ^ (10 * (5 * u)) * scaleBarrier X u := by
  have hb : X + 2 ^ (10 * (5 * u)) ≤ 2 ^ u * scaleBarrier X u := by
    rw [show 10 * (5 * u) = 50 * u by omega]
    exact scaleBarrier_mul X u
  calc
    _ ≤ 2 ^ u * (3 ^ (6 * (5 * u)) * (2 ^ u * scaleBarrier X u)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = (2 ^ u * (2 ^ u * 3 ^ (6 * (5 * u)))) * scaleBarrier X u := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (scale_coeff u)

def coalescenceRate (t H : ℕ) : ℝ :=
  Real.sqrt ((1 + Real.log (2 + (H : ℝ))) / ((t : ℝ) + 1))

theorem coalescenceRate_mono {t d H : ℕ} (h : d ≤ H) :
    coalescenceRate t d ≤ coalescenceRate t H := by
  unfold coalescenceRate
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add_left
  apply Real.log_le_log (by positivity)
  exact add_le_add_left (by exact_mod_cast h) _

/-- Purely explicit finite dynamical budget; pi(X) is the literal prime count.
The two sieve errors of size 1/pi(X) are retained. -/
def dynamicsBudget (X H u : ℕ) (C K : ℝ) : ℝ :=
  (scaleBarrier X u : ℝ) / ((primesUpTo X).card : ℝ) +
    C * heavyFractionBound (5 * u) +
    C * K * coalescenceRate u H +
    2 / ((primesUpTo X).card : ℝ)

/-- Main finite estimate: the only analytic inputs are the coalescence
residue estimate and the prime-residue upper bound. -/
theorem finite_dynamics_of_coalescence
    (hCoal : Coalescence2026) (hSieve : PrimeResidueUpper) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ X H u : ℕ, 2 ≤ X → 0 < H → 0 < u → 2 ^ (100 * u) ≤ X →
        disagreement X H ≤ dynamicsBudget X H u C K := by
  obtain ⟨C, hC, hS⟩ := hSieve
  obtain ⟨K, hK, hCo⟩ := hCoal.estimate
  refine ⟨C, K, hC, hK, ?_⟩
  intro X H u hX hH hu hscale
  have hbig : ((2 : ℕ) ^ (10 * (5 * u))) ^ 2 ≤ X := by
    rw [← pow_mul, show 10 * (5 * u) * 2 = 100 * u by omega]
    exact hscale
  have hsmall : ((2 : ℕ) ^ u) ^ 2 ≤ X := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_of_le (by omega) (show u * 2 ≤ 100 * u by omega)).trans hscale
  apply disagreement_le_of_row_bound X H hH
  intro d hd
  have hd' := Finset.mem_Icc.mp hd
  have hdpos : 0 < d := by omega
  have hheavySet : heavyResidues (5 * u) ⊆ Finset.range (2 ^ (10 * (5 * u))) :=
    Finset.filter_subset _ _
  have hcoalSet : badCoalescenceResidues u d ⊆ Finset.range (2 ^ u) := by
    classical
    unfold badCoalescenceResidues
    exact Finset.filter_subset _ _
  have hheavy :
      primeMean X (fun p => if p % (2 ^ (10 * (5 * u))) ∈ heavyResidues (5 * u) then 1 else 0) ≤
        C * heavyFractionBound (5 * u) + ((primesUpTo X).card : ℝ)⁻¹ := by
    rw [primeMean_indicator_eq_fraction]
    exact (hS X (10 * (5 * u)) hX hbig _ hheavySet).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (heavyFraction_le (5 * u)) hC.le) _)
  have hcd :
      ((badCoalescenceResidues u d).card : ℝ) / (2 : ℝ)^u ≤
        K * coalescenceRate u H := by
    exact (hCo u d hu hdpos).trans
      (mul_le_mul_of_nonneg_left (coalescenceRate_mono hd'.2) hK.le)
  have hmerge :
      primeMean X (fun p => if p % (2 ^ u) ∈ badCoalescenceResidues u d then 1 else 0) ≤
        C * (K * coalescenceRate u H) + ((primesUpTo X).card : ℝ)⁻¹ := by
    rw [primeMean_indicator_eq_fraction]
    exact (hS X u hX hsmall _ hcoalSet).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hcd hC.le) _)
  calc
    _ ≤ _ := shiftError_le_cover hCoal X (scaleBarrier X u) u (5 * u) d hdpos
      (scale_condition X u)
    _ ≤ (scaleBarrier X u : ℝ) / ((primesUpTo X).card : ℝ) +
        (C * heavyFractionBound (5 * u) + ((primesUpTo X).card : ℝ)⁻¹) +
        (C * (K * coalescenceRate u H) + ((primesUpTo X).card : ℝ)⁻¹) :=
      add_le_add (add_le_add (smallPrimeMean_le X (scaleBarrier X u)) hheavy) hmerge
    _ = dynamicsBudget X H u C K := by
      unfold dynamicsBudget
      rw [div_eq_mul_inv (2 : ℝ)]
      ring

end AttackOnCollatz
