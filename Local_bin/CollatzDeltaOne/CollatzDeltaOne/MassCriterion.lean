import CollatzDeltaOne.Prefix

/-!
The proposed exact lower bound has an equivalent test with natural
quantifiers and a rational comparison. Its equivalence uses the density
limit in Prefix. No claim is made that the test itself has been proved.
-/
namespace CollatzDeltaOne
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

def finiteMass (t : ℕ) : ℚ := ∑ n ∈ Inverse.layer t, (n : ℚ)⁻¹

def rationalReserve (q l : ℕ) : ℚ :=
  99 / 1000 * ((2 * (l:ℚ))^q / 4^(q*l))

/-- Each pair (d,t) requires just one finite inverse layer. The same
index d controls both the allowed error and the minimum depth. -/
def FiniteMassCriterion : Prop :=
  ∀ d : ℕ, ∃ t : ℕ, d ≤ t ∧
    rationalReserve Q L < 4 * finiteMass t + 1 / ((d:ℚ)+1)

private theorem cast_reserve (q l : ℕ) :
    (rationalReserve q l : ℝ) =
      99 / 1000 * ((2 * (l:ℝ))^q / 4^(q*l)) := by
  have hp (x : ℚ) (n : ℕ) : ((x^n : ℚ) : ℝ) = (x:ℝ)^n :=
    map_pow (Rat.castHom ℝ) x n
  simp only [rationalReserve, Rat.cast_mul, Rat.cast_div, hp, Rat.cast_natCast, Rat.cast_ofNat]

theorem cast_finiteMass (t : ℕ) : (finiteMass t : ℝ) = Inverse.mass t := by
  have hs := map_sum (Rat.castHom ℝ) (fun n : ℕ => (n:ℚ)⁻¹) (Inverse.layer t)
  simpa only [finiteMass, Inverse.mass, Rat.coe_castHom, Rat.cast_inv, Rat.cast_natCast] using hs

private theorem cast_test (d t : ℕ) :
    rationalReserve Q L < 4 * finiteMass t + 1 / ((d:ℚ)+1) ↔
      kappa < 4 * Inverse.mass t + 1 / ((d:ℝ)+1) := by
  have hr : (rationalReserve Q L : ℝ) = kappa := cast_reserve Q L
  rw [← Rat.cast_lt (K := ℝ), hr]
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one, cast_finiteMass]

private theorem cofinal_test {m : ℕ → ℝ} {a b : ℝ} (h : Tendsto m atTop (𝓝 a)) :
    b ≤ a ↔ ∀ d : ℕ, ∃ t : ℕ, d ≤ t ∧ b < m t + 1 / ((d:ℝ)+1) := by
  constructor
  · intro hb d
    have hpos : (0:ℝ) < 1 / ((d:ℝ)+1) := by positivity
    have hlo : b - 1 / ((d:ℝ)+1) < a := (sub_lt_self _ hpos).trans_le hb
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop d).and (h.eventually (lt_mem_nhds hlo))).exists
    exact ⟨t,ht,sub_lt_iff_lt_add.mp hu⟩
  · intro test
    by_contra! hgt
    let ε := (b - a) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr hgt)
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (h.eventually (gt_mem_nhds (lt_add_of_pos_right a he)))
    obtain ⟨j,hj⟩ := exists_nat_gt (1 / ε)
    let d := max j N
    have hjd : (j : ℝ) ≤ d := Nat.cast_le.mpr (le_max_left j N)
    have hsmall : (1:ℝ) / ((d:ℝ)+1) < ε := by
      have hh := (div_lt_iff₀ he).mp hj
      apply (div_lt_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
      linarith only [hh,he,mul_le_mul_of_nonneg_right hjd he.le]
    obtain ⟨t,ht,hb⟩ := test d
    have hu : m t < a + ε := hN t ((le_max_right j N).trans ht)
    have heq : a + ε + ε = b := by unfold ε; ring
    exact (lt_irrefl b) (hb.trans_le ((add_lt_add hu hsmall).le.trans_eq heq))

private theorem recover_mass {A : ℝ} (h : lower ≤ A / drift) : kappa ≤ 4*A := by
  unfold lower at h
  have hp := drift_pos
  have hc := (div_le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) hp) hp).mp h
  apply le_of_mul_le_mul_right _ hp
  exact hc.trans_eq (by ring)

/-- No steering or rank hypotheses enter this equivalence. -/
theorem explicit_iff_finite :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY ↔ FiniteMassCriterion := by
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  have hw : Tendsto (fun t => 4 * Inverse.mass t) atTop (𝓝 (4*A)) :=
    ha.const_mul (4:ℝ)
  have he : kappa ≤ 4*A ↔ FiniteMassCriterion := by
    unfold FiniteMassCriterion
    simp only [cast_test]
    exact cofinal_test hw
  constructor
  · rintro ⟨_,δ,hl,_,hδ⟩
    have hd : δ = A / drift := tendsto_nhds_unique hδ ht
    exact he.mp (recover_mass (hl.trans_eq hd))
  · intro hf
    exact ⟨lower_pos,A / drift,lower_of_mass (he.mpr hf),hu,ht⟩

end CollatzDeltaOne
