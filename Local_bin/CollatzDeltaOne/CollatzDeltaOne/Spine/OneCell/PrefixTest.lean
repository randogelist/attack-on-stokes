import CollatzDeltaOne.MassCriterion
import CollatzDeltaOne.Spine.OneCell.Horizons
import CollatzDeltaOne.Spine.OneCell.LogBracket

/-! A rational test for the exact r7 bound on ordinary prefixes.
The precision m is independent of the cutoff X and time T.
Only the statements specialize the rational reserve to its large exponents.
-/
namespace CollatzDeltaOne.OneCell
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

def prefixCheck (p : ℚ) (m X T : ℕ) : Bool :=
  decide (p < 2 * (logFloor m + 1 / (m:ℚ)) *
    (((witnessed X T).card : ℚ) / (X:ℚ)))

/-- Each precision requires one sufficiently large cutoff. -/
def PrefixTests (p : ℚ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ X T : ℕ, m ≤ X ∧ prefixCheck p m X T = true

/-- At fixed precision, after a threshold, one time works on any
specified finite interval of cutoffs beginning at that threshold. -/
def PrefixBlocks (p : ℚ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ N : ℕ, m ≤ N ∧ ∀ Y : ℕ, N ≤ Y →
    ∃ T : ℕ, ∀ X : ℕ, N ≤ X → X ≤ Y → prefixCheck p m X T = true

theorem check_iff (p : ℚ) (m X T : ℕ) :
    prefixCheck p m X T = true ↔
      (p:ℝ) < 2 * ((logFloor m : ℝ) + 1 / (m:ℝ)) *
        (((witnessed X T).card : ℝ) / (X:ℝ)) := by
  rw [prefixCheck, decide_eq_true_eq, ← Rat.cast_lt (K := ℝ)]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

private theorem reserve_cast (q l : ℕ) :
    (rationalReserve q l : ℝ) =
      99 / 1000 * ((2 * (l:ℝ))^q / 4^(q*l)) := by
  have hp (x : ℚ) (n : ℕ) : ((x^n : ℚ) : ℝ) = (x:ℝ)^n :=
    map_pow (Rat.castHom ℝ) x n
  simp only [rationalReserve, Rat.cast_mul, Rat.cast_div, hp, Rat.cast_natCast,
    Rat.cast_ofNat]

theorem reserve_eq : (rationalReserve Q L : ℝ) = kappa :=
  reserve_cast Q L

theorem log_strict (m : ℕ) (hm : 0 < m) :
    Real.log (4/3) < (logFloor m : ℝ) + 1 / (m:ℝ) := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hlt : (m:ℝ) < 3 * (m:ℝ) := by linarith only [hp]
  have hdiv : 1 / (3 * (m:ℝ)) < 1 / (m:ℝ) := one_div_lt_one_div_of_lt hp hlt
  linarith only [(logFloor_bounds m hm).2.2,hdiv]

theorem tests_of_blocks {p : ℚ} (h : PrefixBlocks p) : PrefixTests p := by
  intro m hm
  obtain ⟨N,hN,hblock⟩ := h m hm
  obtain ⟨T,hT⟩ := hblock N le_rfl
  exact ⟨N,T,hN,hT N le_rfl le_rfl⟩

private theorem score_le (m X T : ℕ) (hm : 0 < m) :
    2 * ((logFloor m : ℝ) + 1 / (m:ℝ)) * (((witnessed X T).card : ℝ) / (X:ℝ))
      ≤ 2 * (Real.log (4/3) + 1 / (m:ℝ)) * share X := by
  have hc : ((witnessed X T).card : ℝ) ≤ ((Inverse.hits X).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (witnessed_subset_hits X T))
  have hs : ((witnessed X T).card : ℝ) / (X:ℝ) ≤ share X := by
    rw [hits_count] at hc
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg X)
  have hl := (logFloor_bounds m hm).2.1
  have hp : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (add_le_add hl le_rfl) (by norm_num)) hs (by positivity) (by positivity)

/-- The cutoff condition makes any selection X(m) cofinal. Hence the
finite-time lower estimates constrain the unique limit of the full counts. -/
theorem bound_of_tests {p : ℚ} {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    (h : PrefixTests p) : (p:ℝ) ≤ 2 * Real.log (4/3) * δ := by
  have selection (m : ℕ) : ∃ X : ℕ, m ≤ X ∧
      (0 < m → ∃ T : ℕ, prefixCheck p m X T = true) := by
    by_cases hm : 0 < m
    · obtain ⟨X,T,hX,hT⟩ := h m hm
      exact ⟨X,hX,fun _ => ⟨T,hT⟩⟩
    · exact ⟨m,le_rfl,fun hm' => (hm hm').elim⟩
  let X : ℕ → ℕ := fun m => Classical.choose (selection m)
  have hx (m : ℕ) : m ≤ X m := (Classical.choose_spec (selection m)).1
  have hcheck (m : ℕ) : 0 < m → ∃ T : ℕ, prefixCheck p m (X m) T = true :=
    (Classical.choose_spec (selection m)).2
  have hX : Tendsto X atTop atTop :=
    tendsto_atTop.2 fun k => (eventually_ge_atTop k).mono fun m hkm => hkm.trans (hx m)
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  have hlog : Tendsto (fun m : ℕ => Real.log (4/3) + 1 / (m:ℝ))
      atTop (𝓝 (Real.log (4/3))) := by
    have hc : Tendsto (fun _ : ℕ => Real.log (4/3)) atTop (𝓝 (Real.log (4/3))) :=
      tendsto_const_nhds
    simpa only [one_div,add_zero] using hc.add hinv
  have hlim : Tendsto (fun m : ℕ =>
      2 * (Real.log (4/3) + 1 / (m:ℝ)) * share (X m)) atTop
      (𝓝 (2 * Real.log (4/3) * δ)) := (hlog.const_mul 2).mul (ht.comp hX)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  obtain ⟨T,hT⟩ := hcheck m hm
  exact ((check_iff p m (X m) T).mp hT).le.trans (score_le m (X m) T hm)

/-- Strict slack in the rational approximation works even when the
limit equals the exact threshold. The time may depend on Y. -/
theorem blocks_of_bound {p : ℚ} {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    (hδ : 0 < δ) (h : (p:ℝ) ≤ 2 * Real.log (4/3) * δ) : PrefixBlocks p := by
  intro m hm
  let c : ℝ := 2 * ((logFloor m : ℝ) + 1 / (m:ℝ))
  have hlt : (p:ℝ) < c * δ :=
    h.trans_lt (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (log_strict m hm) (by norm_num)) hδ)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((ht.const_mul c).eventually (lt_mem_nhds hlt))
  refine ⟨max m N,le_max_left _ _,?_⟩
  intro Y _
  obtain ⟨T,hT⟩ := exact_through Y
  refine ⟨T,?_⟩
  intro X hx hxy
  apply (check_iff p m X T).mpr
  rw [hT X hxy,hits_count]
  exact hN X ((le_max_right m N).trans hx)

private theorem lower_iff (δ : ℝ) :
    lower ≤ δ ↔ kappa ≤ 2 * Real.log (4/3) * δ := by
  rw [lower,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) drift_pos)]
  rw [show δ * (4 * drift) = 2 * Real.log (4/3) * δ by unfold drift; ring]

theorem blocks_of_explicit (h : CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY) :
    PrefixBlocks (rationalReserve Q L) := by
  obtain ⟨hp,δ,hl,_,ht⟩ := h
  apply blocks_of_bound ht (hp.trans_le hl)
  rw [reserve_eq]
  exact (lower_iff δ).mp hl

theorem explicit_of_tests (h : PrefixTests (rationalReserve Q L)) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨δ,_,hu,ht⟩ := prefix_limit
  have ht' : Tendsto share atTop (𝓝 δ) := ht
  have hb := bound_of_tests ht' h
  rw [reserve_eq] at hb
  exact ⟨lower_pos,δ,(lower_iff δ).mpr hb,hu,ht'⟩

theorem explicit_iff_prefix :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔
      PrefixTests (rationalReserve Q L) :=
  ⟨fun h => tests_of_blocks (blocks_of_explicit h),explicit_of_tests⟩

theorem tests_iff_blocks :
    PrefixTests (rationalReserve Q L) ↔ PrefixBlocks (rationalReserve Q L) :=
  ⟨fun h => blocks_of_explicit (explicit_of_tests h),tests_of_blocks⟩

theorem tests_iff_finite_mass :
    PrefixTests (rationalReserve Q L) ↔ FiniteMassCriterion :=
  explicit_iff_prefix.symm.trans explicit_iff_finite

end CollatzDeltaOne.OneCell
