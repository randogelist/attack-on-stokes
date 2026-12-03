import PriorityBase.ReferenceTails
import PriorityBase.TransverseContinuation

/-! Starting with a regular reference front, its uniform Sobolev charge on
one finite window bounds both the angular Fourier dissipation integral and the
unweighted Fourier mass squared integral of its actual Galerkin towers. -/
namespace PriorityBase.ReferenceBudget
open ModifiedNSE ModifiedNSE.Wiener ModifiedNSE.AllDimensions Measureman MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

variable {d : ℕ}

private theorem freq_nonneg (k : Mode d) : 0 ≤ torusAngularFrequency k := by
  unfold torusAngularFrequency
  positivity

private theorem freq_ge_one {N : ℕ} {k : Mode d} (hk : k ∈ unitModes d N) :
    1 ≤ torusAngularFrequency k := by
  have hn : k ≠ 0 := (Finset.mem_filter.mp hk).2.1
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have hl : 0 < latticeSq k := (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (k j)) (Finset.mem_univ i))
  have one : 1 ≤ (latticeSq k : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ latticeSq k from hl)
  exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (Real.one_le_sqrt.mpr one)

/-- A finite low-mode mass and a small complementary inverse-frequency mass
control the full unweighted mass, at the cost of the first frequency moment. -/
theorem mass_sq_of_split (S : Finset (Mode d)) (N : ℕ) (v : Coeff d) {L ε : ℝ}
    (low : (∑ k ∈ (unitModes d N) ∩ S, mass v k) ≤ L)
    (tail : (∑ k ∈ (unitModes d N) \ S, (torusAngularFrequency k)⁻¹ * mass v k) ≤ ε) :
    (periodicMass N v)^2 ≤ 2*L^2 + 2*ε*periodicDissipation N v ∧
      periodicInverseMass N v ≤ L+ε := by
  classical
  let U := unitModes d N
  let Q := U \ S
  let head := ∑ k ∈ U ∩ S, mass v k
  let high := ∑ k ∈ Q, mass v k
  let r := @torusAngularFrequency d
  let Y := periodicDissipation N v
  have posY : 0 ≤ Y := Finset.sum_nonneg fun k _ => mul_nonneg (freq_nonneg k) (mass_nonneg _ _)
  have nonnegHead : 0 ≤ head := Finset.sum_nonneg fun k _ => mass_nonneg _ _
  have sub : Q ⊆ U := Finset.sdiff_subset
  have split : head + high = periodicMass N v := Finset.sum_inter_add_sum_sdiff U S (mass v)
  have highSq : high^2 ≤ (∑ k ∈ Q, (r k)⁻¹ * mass v k) * ∑ k ∈ Q, r k * mass v k := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun k _ => mul_nonneg (inv_nonneg.mpr (freq_nonneg k)) (mass_nonneg _ _))
      (fun k _ => mul_nonneg (freq_nonneg k) (mass_nonneg _ _))
    intro k hk
    have pos : 0 < r k := zero_lt_one.trans_le (freq_ge_one (sub hk))
    have nonzero : torusAngularFrequency k ≠ 0 := pos.ne'
    exact le_of_eq (by field_simp [nonzero])
  have combine : high^2 ≤ ε*Y := by
    apply highSq.trans
    have sumY : (∑ k ∈ Q, r k * mass v k) ≤ Y := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun k _ _ => mul_nonneg (freq_nonneg k) (mass_nonneg _ _))
    exact mul_le_mul_of_nonneg_left sumY
      (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (freq_nonneg k)) (mass_nonneg _ _))
      |>.trans (mul_le_mul_of_nonneg_right tail posY)
  constructor
  · rw [← split]
    have hhead : head^2 ≤ L^2 := pow_le_pow_left₀ nonnegHead low 2
    nlinarith only [sq_nonneg (head-high),hhead,combine]
  · unfold periodicInverseMass
    rw [← Finset.sum_inter_add_sum_sdiff (unitModes d N) S]
    apply add_le_add _ tail
    apply le_trans _ low
    apply Finset.sum_le_sum
    intro k hk
    have one := freq_ge_one (Finset.mem_inter.mp hk).1
    exact mul_le_of_le_one_left (mass_nonneg v k) (inv_le_one_of_one_le₀ one)

private theorem c_slice {ν : ℝ} {a : Coeff d} (g : PeriodicGalerkinTower ν a) (N : ℕ)
    (k : Mode d) (i : Fin d) : ContinuousOn (fun s => g.coeff N s k i) (Ici 0) := by
  by_cases hk : k ∈ unitModes d N
  · exact fun s hs => (g.equation N s hs k hk i).continuousWithinAt
  · exact continuousOn_const.congr fun s hs => g.support N s hs k hk i

/-- Absorbing the small complementary tail in the native inverse-mass heat
estimate requires no smallness of the reference's low modes. -/
theorem budgets_of_split {ν : ℝ} (hν : 0 < ν) {a : Coeff d} (g : PeriodicGalerkinTower ν a)
    (S : Finset (Mode d)) (N : ℕ) {H L : ℝ} (hH : 0 ≤ H)
    (slices : ∀ t ∈ Icc 0 H, (∑ k ∈ (unitModes d N) ∩ S, mass (g.coeff N t) k) ≤ L ∧
      (∑ k ∈ (unitModes d N) \ S, (torusAngularFrequency k)⁻¹ * mass (g.coeff N t) k) ≤ ν/(4*C d)) :
    let E := ν/(4*C d)
    let G := 2*(L+E+C d*(2*L^2*H))/ν
    (∫ t in (0:ℝ)..H, periodicDissipation N (g.coeff N t)) ≤ G ∧
      (∫ t in (0:ℝ)..H, (periodicMass N (g.coeff N t))^2) ≤ 2*L^2*H+2*E*G := by
  let A := fun t => periodicMass N (g.coeff N t)
  let Y := fun t => periodicDissipation N (g.coeff N t)
  let E := ν/(4*C d)
  let G := 2*(L+E+C d*(2*L^2*H))/ν
  have kpos := C_pos d
  have coeff : 2*C d*E = ν/2 := by dsimp [E]; field_simp; ring
  have nn : 0 ≤ E := by dsimp [E]; positivity
  have ca : ContinuousOn A (Icc 0 H) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_finsetSum _ fun i _ => ((c_slice g N k i).mono Icc_subset_Ici_self).norm
  have cy : ContinuousOn Y (Icc 0 H) := continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ((c_slice g N k i).mono Icc_subset_Ici_self).norm)
  have slice (t : ℝ) (ht : t ∈ Icc 0 H) := mass_sq_of_split S N (g.coeff N t)
    (slices t ht).1 (slices t ht).2
  have integral : (∫ t in (0:ℝ)..H, (A t)^2) ≤ 2*L^2*H + 2*E*(∫ t in (0:ℝ)..H, Y t) := by
    have im : (∫ t in (0:ℝ)..H, (A t)^2) ≤ ∫ t in (0:ℝ)..H, 2*L^2+2*E*Y t :=
      intervalIntegral.integral_mono_on hH ((ca.pow 2).intervalIntegrable_of_Icc hH)
        ((continuousOn_const.add (continuousOn_const.mul cy)).intervalIntegrable_of_Icc hH)
        (fun t ht => (slice t ht).1)
    apply im.trans_eq
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (show IntervalIntegrable (fun t => 2*E*Y t) volume 0 H from
        (continuousOn_const.mul cy).intervalIntegrable_of_Icc hH),
      intervalIntegral.integral_const_mul (2*E) Y,intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    ring
  have energy := periodic_inverse_mass_energy hν.le g N hH
  have x0 : 0 ≤ periodicInverseMass N (g.coeff N H) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (freq_nonneg k)) (mass_nonneg _ _)
  have fromHeat : ν * (∫ t in (0:ℝ)..H, Y t) ≤ L+E+C d*(∫ t in (0:ℝ)..H, (A t)^2) :=
    (le_add_of_nonneg_left x0).trans (energy.trans (add_le_add_left (slice 0 ⟨le_rfl,hH⟩).2 _))
  have grad : (∫ t in (0:ℝ)..H, Y t) ≤ G := by
    apply (le_div_iff₀ hν).mpr
    have gain := fromHeat.trans (add_le_add_right (mul_le_mul_of_nonneg_left integral kpos.le) (L+E))
    simp only [mul_add] at gain
    nlinarith only [gain,congrArg (fun z => z*(∫ t in (0:ℝ)..H,Y t)) coeff]
  exact ⟨grad,integral.trans (add_le_add_right (mul_le_mul_of_nonneg_left grad (by positivity : 0 ≤ 2*E)) _)⟩

/-- A common Sobolev ceiling along arbitrarily late cutoffs gives both
integrated budgets on those same cutoffs, with constants independent of N. -/
theorem cofinal_budgets_of_peak (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {a : Coeff d} (g : PeriodicGalerkinTower ν a) {H : ℝ} (hH : 0 ≤ H)
    (peak : CofinalPeakBound (unitModes d) g.coeff H) :
    ∃ K : ℝ, ∀ n : ℕ, ∃ N ≥ n,
      (∫ t in (0:ℝ)..H, periodicDissipation N (g.coeff N t)) ≤ K ∧
      (∫ t in (0:ℝ)..H, (periodicMass N (g.coeff N t))^2) ≤ K := by
  let E := ν/(4*C d)
  have he : 0 < E := div_pos hν (mul_pos (by norm_num) (C_pos d))
  obtain ⟨S,L,_,split⟩ := ReferenceTails.split_of_cofinal_peak hd he peak
  let G := 2*(L+E+C d*(2*L^2*H))/ν
  refine ⟨max G (2*L^2*H+2*E*G),?_⟩
  intro n
  obtain ⟨N,hN,on⟩ := split n
  have bound := budgets_of_split hν g S N hH (L := L) (fun t ht =>
    ⟨(on t ht.1 ht.2).2,(on t ht.1 ht.2).1.le⟩)
  exact ⟨N,hN,bound.1.trans (le_max_left _ _),bound.2.trans (le_max_right _ _)⟩

/-- On every smooth reference window, both Galerkin budgets are bounded
over all cutoffs. The native upper approximation is needed only for large N;
the remaining finitely many integrals are absorbed in the window constant. -/
theorem budgets_before_lifetime (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) {a : PeriodicDatum d}
    (p : PeriodicInputs ν a) {H : ℝ} (hH : 0 ≤ H) (before : ENNReal.ofReal H < p.lifetime) :
    ∃ K : ℝ, ∀ N : ℕ, (∫ t in (0:ℝ)..H, periodicDissipation N (p.tower.coeff N t)) ≤ K ∧
      (∫ t in (0:ℝ)..H, (periodicMass N (p.tower.coeff N t))^2) ≤ K := by
  let E := ν/(4*C d)
  have he : 0 < E := div_pos hν (mul_pos (by norm_num) (C_pos d))
  obtain ⟨B,hB,field⟩ := p.estimates.compact H hH before
  have finite : B+1 ≠ ⊤ := (ENNReal.add_lt_top.mpr ⟨hB,by norm_num⟩).ne
  obtain ⟨S,split⟩ := ReferenceTails.uniform_split hd (B := (B+1).toReal) ENNReal.toReal_nonneg he
  let L := (S.card:ℝ)*(d:ℝ)*Real.sqrt (B+1).toReal
  let G := 2*(L+E+C d*(2*L^2*H))/ν
  let R := max G (2*L^2*H+2*E*G)
  let Y := fun N => ∫ t in (0:ℝ)..H, periodicDissipation N (p.tower.coeff N t)
  let A := fun N => ∫ t in (0:ℝ)..H, (periodicMass N (p.tower.coeff N t))^2
  obtain ⟨n₀,upper⟩ := eventually_atTop.mp (p.approximation.upper H hH before)
  have late (N : ℕ) (hn : n₀ ≤ N) : Y N ≤ R ∧ A N ≤ R := by
    have cap (t : ℝ) (ht : t ∈ Icc 0 H) :
        spectralSquare (unitModes d N) (p.tower.coeff N t) ≤ (B+1).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal finite).mp ((upper N hn t ht).trans (add_le_add_left (field t ht) 1))
    have bound := budgets_of_split hν p.tower S N hH (L := L) (fun t ht =>
      ⟨(split N _ (cap t ht)).2,(split N _ (cap t ht)).1.le⟩)
    exact ⟨bound.1.trans (le_max_left _ _),bound.2.trans (le_max_right _ _)⟩
  let Q := ∑ m ∈ Finset.range n₀, (|Y m|+|A m|)
  refine ⟨max R Q,fun N => ?_⟩
  by_cases hn : n₀ ≤ N
  · exact ⟨(late N hn).1.trans (le_max_left _ _),(late N hn).2.trans (le_max_left _ _)⟩
  · have one : |Y N|+|A N| ≤ Q := Finset.single_le_sum (f := fun m => |Y m|+|A m|) (fun m _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_range.mpr (lt_of_not_ge hn))
    have upperQ := one.trans (le_max_right R Q)
    exact ⟨(le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans upperQ),
      (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans upperQ)⟩

theorem budgets_of_regular (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) {a : PeriodicDatum d}
    (p : PeriodicInputs ν a) (regular : Periodic.Regular ν a.val) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, ∀ N : ℕ, (∫ t in (0:ℝ)..H, periodicDissipation N (p.tower.coeff N t)) ≤ K ∧
      (∫ t in (0:ℝ)..H, (periodicMass N (p.tower.coeff N t))^2) ≤ K :=
  budgets_before_lifetime hd hν p hH (by
    rw [(Periodic.regular_iff_lifetime_top p.front).mp regular]
    exact ENNReal.ofReal_lt_top)

/-- The cutoff-integrated angular Fourier gradient gives a necessary and
sufficient native regularity criterion, even with window-dependent cutoffs. -/
theorem regular_iff_cofinal_gradient (hd : 1 ≤ d) {ν : ℝ} (hν : 0 < ν) {a : PeriodicDatum d}
    (p : PeriodicInputs ν a) : Periodic.Regular ν a.val ↔
      ∀ h : ℕ, ∃ K : ℝ, ∀ n : ℕ, ∃ N ≥ n,
        (∫ s in (0:ℝ)..((h:ℝ)+1), periodicDissipation N (p.tower.coeff N s)) ≤ K := by
  constructor
  · intro regular h
    obtain ⟨K,budgets⟩ := budgets_of_regular hd hν p regular
      (H := (h:ℝ)+1) (by positivity)
    exact ⟨K,fun n => ⟨n,le_rfl,(budgets n).1⟩⟩
  · exact TransverseContinuation.regular_of_cofinal_gradient p hν

end
end PriorityBase.ReferenceBudget
