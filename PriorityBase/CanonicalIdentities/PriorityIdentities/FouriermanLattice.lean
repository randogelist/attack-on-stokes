import Mathlib.Analysis.PSeries
import Mathlib.Data.Pi.Interval
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open MeasureTheory
open scoped BigOperators
namespace Mejor.Fourierman

/-- The box of lattice modes with every coordinate between -n and n. -/
noncomputable def fouriermanLatticeBox (d n : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))

private theorem latticeBox_mono (d n : ℕ) :
    fouriermanLatticeBox d n ⊆ fouriermanLatticeBox d (n + 1) :=
  Finset.Icc_subset_Icc (fun _ => by dsimp; omega) (fun _ => by dsimp; omega)

private theorem latticeBox_card (d n : ℕ) :
    (fouriermanLatticeBox d n).card = (2 * n + 1) ^ d := by
  unfold fouriermanLatticeBox
  rw [Pi.card_Icc]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- A shell of outer radius n+1 has at most a dimensional constant times
(n+1)^(d-1) lattice points. -/
theorem fourierman_lattice_shell_card (d n : ℕ) :
    (((fouriermanLatticeBox d (n + 1) \ fouriermanLatticeBox d n).card : ℕ) : ℝ) ≤
      2 * d * (3 : ℝ) ^ (d - 1) * (n + 1 : ℝ) ^ (d - 1) := by
  rw [Finset.card_sdiff_of_subset (latticeBox_mono d n), latticeBox_card, latticeBox_card,
    Nat.cast_sub (Nat.pow_le_pow_left (by omega) d)]
  push_cast
  let a : ℝ := 2 * (n + 1 : ℝ) + 1
  let c : ℝ := 2 * n + 1
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hca : c ≤ a := by dsimp [c, a]; linarith
  have h := abs_pow_sub_pow_le a c d
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hc hca _)),
    abs_of_nonneg (sub_nonneg.mpr hca), abs_of_nonneg (hc.trans hca), abs_of_nonneg hc,
    max_eq_left hca] at h
  have he : a - c = 2 := by dsimp [a, c]; ring
  rw [he] at h
  refine h.trans ?_
  rw [mul_assoc (2 * (d : ℝ)), ← mul_pow]
  gcongr
  dsimp [a]
  linarith

/-- The actual Euclidean frequency length on the integer lattice. -/
noncomputable def fouriermanLatticeLength {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  Real.sqrt (∑ i, (k i : ℝ) ^ 2)

private theorem shell_le_latticeLength {d n : ℕ} {k : Fin d → ℤ}
    (hk : k ∈ fouriermanLatticeBox d (n + 1) \ fouriermanLatticeBox d n) :
    (n + 1 : ℝ) ≤ fouriermanLatticeLength k := by
  have hnot := (Finset.mem_sdiff.mp hk).2
  have hex : ∃ i, k i < -(n : ℤ) ∨ (n : ℤ) < k i := by
    by_contra! h
    exact hnot (Finset.mem_Icc.mpr ⟨fun i => (h i).1, fun i => (h i).2⟩)
  obtain ⟨i, hi⟩ := hex
  have hcoord : (n + 1 : ℝ) ^ 2 ≤ (k i : ℝ) ^ 2 := by
    rcases hi with h | h
    · have h' : (k i : ℝ) ≤ -(n + 1 : ℝ) := by exact_mod_cast (show k i ≤ -((n : ℤ) + 1) by omega)
      simpa using (pow_le_pow_left₀ (by positivity : 0 ≤ (n + 1 : ℝ)) (by linarith : (n + 1 : ℝ) ≤ -(k i : ℝ)) 2)
    · have h' : (n + 1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (show (n : ℤ) + 1 ≤ k i by omega)
      exact pow_le_pow_left₀ (by positivity) h' 2
  unfold fouriermanLatticeLength
  exact Real.le_sqrt_of_sq_le (hcoord.trans (Finset.single_le_sum
    (f := fun j : Fin d => (k j : ℝ) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)))

/-- The nonzero periodic heat weight paired with the Fourierman budget. -/
noncomputable def fouriermanLatticeHeatWeight {d : ℕ} (b : ℝ) (k : Fin d → ℤ) : ℝ :=
  if k = 0 then 0 else
    Real.exp (-b * fouriermanLatticeLength k ^ 2) / fouriermanLatticeLength k ^ (d - 1)

private theorem latticeHeatWeight_nonneg {d : ℕ} (b : ℝ) (k : Fin d → ℤ) :
    0 ≤ fouriermanLatticeHeatWeight b k := by
  unfold fouriermanLatticeHeatWeight fouriermanLatticeLength
  split <;> positivity

private theorem lattice_shell_mass_le (d n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ k ∈ fouriermanLatticeBox d (n + 1) \ fouriermanLatticeBox d n,
      fouriermanLatticeHeatWeight b k ≤
      2 * d * (3 : ℝ) ^ (d - 1) * Real.exp (-b * (n + 1 : ℝ) ^ 2) := by
  let R := (n + 1 : ℝ)
  let c := Real.exp (-b * R ^ 2) / R ^ (d - 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let shell := fouriermanLatticeBox d (n + 1) \ fouriermanLatticeBox d n
  have hpoint (k) (hk : k ∈ shell) : fouriermanLatticeHeatWeight b k ≤ c := by
    have hl : R ≤ fouriermanLatticeLength k := shell_le_latticeLength hk
    unfold fouriermanLatticeHeatWeight
    split
    · exact hc
    · dsimp [c]
      apply div_le_div₀ (Real.exp_pos _).le _ (by positivity) (pow_le_pow_left₀ hR.le hl _)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hR.le hl 2) (by linarith)
  calc
    _ ≤ (shell.card : ℝ) * c := by simpa [nsmul_eq_mul] using shell.sum_le_card_nsmul _ c hpoint
    _ ≤ (2 * d * (3 : ℝ) ^ (d - 1) * R ^ (d - 1)) * c :=
      mul_le_mul_of_nonneg_right (fourierman_lattice_shell_card d n) hc
    _ = _ := by dsimp only [c, R]; field_simp [ne_of_gt hR, R]

private theorem lattice_boxes_exhaust {d : ℕ} (F : Finset (Fin d → ℤ)) :
    ∃ n, F ⊆ fouriermanLatticeBox d n := by
  let n := ∑ k ∈ F, ∑ i, (k i).natAbs
  refine ⟨n, ?_⟩
  intro k hk
  have h (i : Fin d) : |k i| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (Finset.single_le_sum (f := fun j : Fin d => (k j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun k : Fin d → ℤ => ∑ j, (k j).natAbs) (fun _ _ => Nat.zero_le _) hk)
  exact Finset.mem_Icc.mpr ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

/-- All-dimensional lattice counterpart of the radial Gaussian estimate.
The mean-zero convention omits k=0 and the Fourier radius is Euclidean. -/
theorem fourierman_lattice_heat_mass (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Summable (fouriermanLatticeHeatWeight (d := d) b) ∧
      (∑' k : Fin d → ℤ, fouriermanLatticeHeatWeight b k) ≤
        (2 * d * (3 : ℝ) ^ (d - 1)) * (Real.sqrt (Real.pi / b) / 2) := by
  let g (x : ℝ) := Real.exp (-b * x ^ 2)
  let C := 2 * (d : ℝ) * 3 ^ (d - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hanti : AntitoneOn g (Set.Ici 0) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (by linarith))
  have hi : IntegrableOn g (Set.Ioi 0) volume := integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb
  have hn (r : ℝ) : 0 ≤ g r := (Real.exp_pos _).le
  have hs : Summable (fun n : ℕ => g (n + 1 : ℕ)) :=
    (hanti.summable_of_integrableOn_Ioi_zero hi (fun x _ => hn x)).comp_injective Nat.succ_injective
  have hbox (n : ℕ) : ∑ k ∈ fouriermanLatticeBox d n, fouriermanLatticeHeatWeight b k ≤
      C * ∑ j ∈ Finset.range n, g (j + 1 : ℕ) := by
    induction n with
    | zero =>
      have he : fouriermanLatticeBox d 0 = {0} := by
        change Finset.Icc (fun _ : Fin d => -(0 : ℤ)) (fun _ => (0 : ℤ)) = {0}
        simp
        rfl
      simp [he, fouriermanLatticeHeatWeight]
    | succ n ih =>
      rw [← Finset.sum_sdiff (latticeBox_mono d n), Finset.sum_range_succ, mul_add]
      have h := lattice_shell_mass_le d n hb
      simp only [Nat.cast_add, Nat.cast_one]
      dsimp only [g, C] at *
      push_cast at *
      linarith
  have hall (F : Finset (Fin d → ℤ)) : ∑ k ∈ F, fouriermanLatticeHeatWeight b k ≤
      C * (Real.sqrt (Real.pi / b) / 2) := by
    obtain ⟨n, hF⟩ := lattice_boxes_exhaust F
    refine (Finset.sum_le_sum_of_subset_of_nonneg hF (fun k _ _ => latticeHeatWeight_nonneg b k)).trans
      ((hbox n).trans (mul_le_mul_of_nonneg_left ?_ hC))
    refine (hs.sum_le_tsum _ (fun j _ => hn _)).trans ?_
    exact (hanti.tsum_add_one_le_integral hi (fun x _ => hn x)).trans_eq (integral_gaussian_Ioi b)
  exact ⟨summable_of_sum_le (latticeHeatWeight_nonneg b) hall,
    Real.tsum_le_of_sum_le (latticeHeatWeight_nonneg b) hall⟩

private theorem latticeLength_pos {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < fouriermanLatticeLength k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun i _ => sq_nonneg (k i : ℝ))
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩)

/-- Heat turns the dimensional Fourier budget of a mean-zero periodic
slice into an absolutely summable family with the quarter-power time scale. -/
theorem fourierman_periodic_heat_fourierL1 {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → ℤ) → E) (hzero : f 0 = 0) {b : ℝ} (hb : 0 < b)
    (hQ : Summable (fun k => fouriermanLatticeLength k ^ (d - 1) * ‖f k‖ ^ 2)) :
    Summable (fun k => Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖) ∧
    (∑' k, Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖) ≤
      Real.sqrt ((2 * d * (3 : ℝ) ^ (d - 1)) * (Real.sqrt (Real.pi / (2 * b)) / 2)) *
        Real.sqrt (∑' k, fouriermanLatticeLength k ^ (d - 1) * ‖f k‖ ^ 2) := by
  let K := fouriermanLatticeHeatWeight (d := d) (2 * b)
  let Q (k : Fin d → ℤ) := fouriermanLatticeLength k ^ (d - 1) * ‖f k‖ ^ 2
  have hK (k) : 0 ≤ K k := latticeHeatWeight_nonneg _ k
  have hq (k) : 0 ≤ Q k := by dsimp [Q, fouriermanLatticeLength]; positivity
  obtain ⟨hs, hmass⟩ := fourierman_lattice_heat_mass d (b := 2 * b) (by positivity)
  have he (k) : Real.sqrt (K k) * Real.sqrt (Q k) =
      Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖ := by
    by_cases hz : k = 0
    · simp [hz, hzero, Q]
    have hpos := latticeLength_pos hz
    rw [← Real.sqrt_mul (hK k)]
    have hpow : Real.exp (-(2 * b) * fouriermanLatticeLength k ^ 2) =
        Real.exp (-b * fouriermanLatticeLength k ^ 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp only [K, Q]
    rw [fouriermanLatticeHeatWeight, if_neg hz, hpow, ← Real.sqrt_sq
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg (f k)))]
    congr 1
    field_simp [hpos.ne']
  have hall (F : Finset (Fin d → ℤ)) :
      ∑ k ∈ F, Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖ ≤
      Real.sqrt ((2 * d * (3 : ℝ) ^ (d - 1)) * (Real.sqrt (Real.pi / (2 * b)) / 2)) *
        Real.sqrt (∑' k, Q k) := by
    simp_rw [← he]
    refine (Real.sum_sqrt_mul_sqrt_le F hK hq).trans ?_
    apply mul_le_mul (Real.sqrt_le_sqrt ((hs.sum_le_tsum F (fun k _ => hK k)).trans hmass))
      (Real.sqrt_le_sqrt (hQ.sum_le_tsum F (fun k _ => hq k))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hn : 0 ≤ (fun k => Real.exp (-b * fouriermanLatticeLength k ^ 2) * ‖f k‖) :=
    fun k => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact ⟨summable_of_sum_le hn hall, Real.tsum_le_of_sum_le hn hall⟩


/-- Reciprocal elliptic multiplier used to dominate the Fourier coefficients
of a periodic field with bounded iterated (1-Δ) derivatives. -/
noncomputable def fouriermanLatticeResolvent {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ((1 + (2 * Real.pi * fouriermanLatticeLength k) ^ 2) ^ ((d-1)+2))⁻¹

theorem fourierman_lattice_resolvent_summable (d : ℕ) :
    Summable (fouriermanLatticeResolvent (d := d)) := by
  let W := fouriermanLatticeResolvent (d := d)
  let C := 2 * (d : ℝ) * (3 : ℝ) ^ (d-1)
  let g (n : ℕ) := ((n+1 : ℝ)^2)⁻¹
  have hn (k : Fin d → ℤ) : 0 ≤ W k := by dsimp [W, fouriermanLatticeResolvent]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : Summable g := by
    simpa [g, Function.comp_def] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective Nat.succ_injective
  have hscale : 1 ≤ 2 * Real.pi := calc
    1 = Real.sin (Real.pi / 2) := Real.sin_pi_div_two.symm
    _ ≤ Real.pi / 2 := Real.sin_le Real.pi_div_two_pos.le
    _ ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have shell (n : ℕ) : ∑ k ∈ fouriermanLatticeBox d (n+1) \ fouriermanLatticeBox d n, W k ≤ C * g n := by
    let R := (n+1 : ℝ)
    have hR : 0 < R := by dsimp [R]; positivity
    let S := fouriermanLatticeBox d (n+1) \ fouriermanLatticeBox d n
    have H (k) (hk : k ∈ S) : W k ≤ (R ^ ((d-1)+2))⁻¹ := by
      have hl := shell_le_latticeLength hk
      have hlen : 0 ≤ fouriermanLatticeLength k := Real.sqrt_nonneg _
      have hw : R ≤ 2 * Real.pi * fouriermanLatticeLength k :=
        hl.trans (le_mul_of_one_le_left hlen hscale)
      unfold W fouriermanLatticeResolvent
      apply inv_anti₀ (pow_pos hR _)
      exact pow_le_pow_left₀ hR.le (by nlinarith [sq_nonneg (2*Real.pi*fouriermanLatticeLength k - 1/2)]) _
    calc
      _ ≤ (S.card : ℝ) * (R ^ ((d-1)+2))⁻¹ := by simpa [nsmul_eq_mul] using S.sum_le_card_nsmul _ _ H
      _ ≤ (C * R^(d-1)) * (R ^ ((d-1)+2))⁻¹ := mul_le_mul_of_nonneg_right (fourierman_lattice_shell_card d n) (by positivity)
      _ = _ := by dsimp only [g]; change _ = C * (R^2)⁻¹; rw [pow_add]; field_simp [hR.ne']
  have box (n : ℕ) : ∑ k ∈ fouriermanLatticeBox d n, W k ≤ 1 + C * ∑ j ∈ Finset.range n, g j := by
    induction n with
    | zero =>
      have he : fouriermanLatticeBox d 0 = {0} := by
        change Finset.Icc (fun _ : Fin d => -(0 : ℤ)) (fun _ : Fin d => (0 : ℤ)) = {0}; simp; rfl
      simp [he, W, fouriermanLatticeResolvent, fouriermanLatticeLength]
    | succ n ih =>
      rw [← Finset.sum_sdiff (latticeBox_mono d n), Finset.sum_range_succ, mul_add]
      linarith [shell n]
  apply summable_of_sum_le hn (c := 1 + C * ∑' j, g j)
  intro F
  obtain ⟨n,hF⟩ := lattice_boxes_exhaust F
  refine (Finset.sum_le_sum_of_subset_of_nonneg hF (fun k _ _ => hn k)).trans ((box n).trans ?_)
  gcongr
  exact hg.sum_le_tsum _ (fun j _ => by dsimp [g]; positivity)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.fourierman_lattice_heat_mass
#print axioms Mejor.Fourierman.fourierman_periodic_heat_fourierL1

#print axioms Mejor.Fourierman.fourierman_lattice_resolvent_summable
