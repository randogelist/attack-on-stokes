import Ramanujanse.T3Liouville.WindowApprox.main
import MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound

/-!
Comparison of a varying Galerkin datum with a fixed smooth initial front.
The uniform constants depend on the front and slab. Only the initial
projected H¹ discrepancy is required to be small for the varying datum.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace T3Liouville.R89

/-- Subtract the projected reference dynamics independently of the datum
that supplied the initial condition for the finite solution. -/
private theorem mixed_error_deriv
    (ν S : ℝ) (a : Field) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a u p)
    (N : ℕ) {z : Field} (g : GalerkinSolution ν z N)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) S)
    (k : Frequency) (hk : k ∈ cutoffModes N) (i : Fin 3) :
    HasDerivAt
      (fun r => (g.coeff r - cutoffCoeff N (datumFourierCoeff (u r))) k i)
      (galerkinRhs ν N (g.coeff t - cutoffCoeff N (datumFourierCoeff (u t))) k i +
        cutoffCoeff N (fun l => coefficientLeray l
          (datumFourierCoeff (finiteReferenceErrorForcing N (u t)
            (cutoffCoeff N (datumFourierCoeff (u t)))
            (g.coeff t - cutoffCoeff N (datumFourierCoeff (u t)))) l)) k i) t := by
  let b : ℝ → FourierCoeff := fun r => cutoffCoeff N (datumFourierCoeff (u r))
  let w : FourierCoeff := g.coeff t - b t
  have hU := initial_front_smooth_slices ν S a u p H t ⟨ht.1.le, ht.2⟩
  have hbreal : SpectralReality (b t) :=
    cutoffCoeff_preserves_reality N (datumFourierCoeff_reality (u t))
  have hwsupp : ∀ l : Frequency, l ∉ cutoffModes N → ∀ j : Fin 3, w l j = 0 := by
    intro l hl j
    change g.coeff t l j - cutoffCoeff N (datumFourierCoeff (u t)) l j = 0
    rw [g.mode_support t ht.1.le l hl j, cutoffCoeff_apply_of_not_mem _ hl j]
    simp
  have hwreal : SpectralReality w := by
    intro l j
    change g.coeff t (-l) j - b t (-l) j = star (g.coeff t l j - b t l j)
    rw [g.real_symmetry t ht.1.le l j, hbreal l j, star_sub]
  have hsum : g.coeff t = w + b t := by
    dsimp [w]
    simp
  have hg := (g.equation t ht.1.le k hk i).hasDerivAt (Ici_mem_nhds ht.1)
  have hb : HasDerivAt (fun r => b r k i)
      (-((ν * (2 * Real.pi) ^ 2 * (galerkinFreqSq k : ℝ) : ℝ) : ℂ) * b t k i -
        coefficientLeray k (datumFourierCoeff (convection (u t)) k) i) t := by
    simpa only [b, cutoffCoeff, if_pos hk] using
      initial_front_cutoff_fourier_hasDerivAt ν S a u p H N k i t ht
  have hd := hg.sub hb
  rw [finite_error_rhs_identity ν N (u t) (g.coeff t) (b t) w hU.smooth hsum
    (g.mode_support t ht.1.le) (g.real_symmetry t ht.1.le) hwsupp hwreal k hk i] at hd
  exact hd

/-- Both the differential constants and the projection forcing are
independent of the varying Galerkin datum z. -/
private theorem mixed_error_differential
    (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ (z : SmoothDatum) (n : ℕ) (t : ℝ),
      t ∈ Ioo (0 : ℝ) T →
      ∃ d : ℝ,
        HasDerivAt
          (fun r => coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν z u n r))
          d t ∧
        d ≤ C * (coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν z u n t) +
              (coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν z u n t)) ^ 3) +
            A / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀, hcross⟩ := FINITE_ERROR_CROSS_ENSTROPHY_INEQUALITY
  obtain ⟨M, hM, hnorm⟩ := initial_front_uniform_C1_norms ν S a.val u p H T hTS
  obtain ⟨K, hK, htail⟩ := initial_front_uniform_physical_H1_tail ν S a.val u p H T hTS
  have hMpos : 0 < M := by linarith
  have hKpos : 0 < K := by linarith
  let C : ℝ := C₀ / ν ^ 3 + 24 * M ^ 2 / ν + 1
  let A : ℝ := 432 * M ^ 2 * K ^ 2 / ν
  have hC : 0 < C := by dsimp [C]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : C₀ / ν ^ 3 ≤ C := by
    dsimp [C]
    have hB : 0 ≤ 24 * M ^ 2 / ν := by positivity
    linarith
  have hB : 24 * M ^ 2 / ν ≤ C := by
    dsimp [C]
    have hL₀ : 0 ≤ C₀ / ν ^ 3 := by positivity
    linarith
  refine ⟨C, A, hC, hA, ?_⟩
  intro z n t ht
  have htS : t ∈ Ioo (0 : ℝ) S := ⟨ht.1, ht.2.trans hTS⟩
  have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have htIco : t ∈ Ico (0 : ℝ) S := ⟨ht.1.le, htS.2⟩
  let b : FourierCoeff := cutoffCoeff (n + 1) (datumFourierCoeff (u t))
  let v : Field := finiteSynthesis (n + 1) b
  let r : Field := u t - v
  let R : Field := physicalReferenceResidual (u t) v r
  have hUs := initial_front_smooth_slices ν S a.val u p H t htIco
  have hvs : ContDiff ℝ ∞ v := finiteSynthesis_contDiff (n + 1) b
  have hrs : ContDiff ℝ ∞ r := hUs.smooth.sub hvs
  have hRc : Continuous R := physicalReferenceResidual_continuous (u t) v r
    hUs.smooth hvs.continuous hrs
  have hvM : ∀ x ∈ unitCube, ‖v x‖ ≤ M := by
    intro x hx
    simpa only [v, b, finiteSynthesis_cutoffCoeff] using
      (hnorm (n + 1) t htIcc x hx).1
  have hDvM : ∀ x ∈ unitCube, ‖fderiv ℝ v x‖ ≤ M := by
    intro x hx
    simpa only [v, b, finiteSynthesis_cutoffCoeff] using
      (hnorm (n + 1) t htIcc x hx).2.1
  have hDUM : ∀ x ∈ unitCube, ‖fderiv ℝ (u t) x‖ ≤ M :=
    fun x hx => (hnorm (n + 1) t htIcc x hx).2.2
  have hRbound := physicalReferenceResidual_l2_le M hMpos.le (u t) v r
    hUs.smooth hvs.continuous hrs hDUM hvM
  have hrtail : (∫ x in unitCube, ‖r x‖ ^ 2) + physicalDissipation r ≤
      12 * (((n + 1 : ℕ) : ℝ)⁻¹ * K) ^ 2 := by
    simpa only [r, v, b, physicalReferenceTail, finiteSynthesis_cutoffCoeff] using
      htail n t htIcc
  have hRsmall : (∫ x in unitCube, ‖R x‖ ^ 2) ≤
      (6 * M ^ 2) * (12 * (((n + 1 : ℕ) : ℝ)⁻¹ * K) ^ 2) :=
    hRbound.trans (mul_le_mul_of_nonneg_left hrtail (by positivity))
  have heq : ∀ k ∈ cutoffModes (n + 1), ∀ i : Fin 3,
      HasDerivWithinAt (fun q => canonicalErrorCoeff ν hν z u n q k i)
        (galerkinRhs ν (n + 1) (canonicalErrorCoeff ν hν z u n t) k i +
          cutoffCoeff (n + 1) (fun l => coefficientLeray l
            (datumFourierCoeff (physicalErrorForcing v
              (finiteSynthesis (n + 1) (canonicalErrorCoeff ν hν z u n t)) R) l)) k i)
        univ t := by
    intro k hk i
    exact (mixed_error_deriv ν S a.val u p H (n + 1)
      (canonicalFamily ν hν z n) t htS k hk i).hasDerivWithinAt
  obtain ⟨d, hd, hineq⟩ := hcross ν hν M hMpos.le (n + 1)
    (canonicalErrorCoeff ν hν z u n) v R hvs hRc hvM hDvM univ t
    (canonicalErrorCoeff_support ν hν z u n t ht.1.le)
    (canonicalErrorCoeff_reality ν hν z u n t ht.1.le)
    (canonicalErrorCoeff_solenoidal ν hν z u n t ht.1.le hUs) heq
  refine ⟨d, hd.hasDerivAt (by simp), ?_⟩
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hforce : (6 / ν) * (∫ x in unitCube, ‖R x‖ ^ 2) ≤
      A / (((n + 1 : ℕ) : ℝ) ^ 2) := by
    calc
      _ ≤ (6 / ν) * ((6 * M ^ 2) *
          (12 * (((n + 1 : ℕ) : ℝ)⁻¹ * K) ^ 2)) :=
        mul_le_mul_of_nonneg_left hRsmall (by positivity)
      _ = _ := by
        dsimp [A]
        field_simp [hν.ne', hN.ne'] <;> ring
  have hD := coefficientDissipation_nonneg (n + 1) (canonicalErrorCoeff ν hν z u n t)
  have hLcub := mul_le_mul_of_nonneg_right hL (pow_nonneg hD 3)
  have hBD := mul_le_mul_of_nonneg_right hB hD
  linarith only [hineq, hLcub, hBD, hforce]

private theorem mixed_coeff_continuous
    (ν : ℝ) (hν : 0 < ν) (a z : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S)
    (n : ℕ) (k : Frequency) (i : Fin 3) :
    ContinuousOn (fun t => canonicalErrorCoeff ν hν z u n t k i)
      (Icc (0 : ℝ) T) := by
  have hc : ContinuousOn (fun t => (canonicalFamily ν hν z n).coeff t k i)
      (Icc (0 : ℝ) T) :=
    ((canonicalFamily ν hν z n).coefficient_continuous k i).mono (fun t ht => ht.1)
  have hv := initial_front_cutoff_fourier_continuousOn_Icc
    ν S a.val u p H (n + 1) k i T hTS
  change ContinuousOn (fun t => (canonicalFamily ν hν z n).coeff t k i -
    cutoffCoeff (n + 1) (datumFourierCoeff (u t)) k i) (Icc (0 : ℝ) T)
  convert! hc.sub hv using 1

/-- Finite summation gives closed-slab continuity of the actual H1 error square. -/
private theorem mixed_error_continuous
    (ν : ℝ) (hν : 0 < ν) (a z : SmoothDatum)
    (S T : ℝ) (u : Velocity) (p : Pressure)
    (H : InitialClassicalFront ν S a.val u p) (hTS : T < S) (n : ℕ) :
    ContinuousOn
      (fun t => coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν z u n t))
      (Icc (0 : ℝ) T) := by
  unfold coefficientDissipation
  apply continuousOn_finsetSum
  intro k hk
  apply continuousOn_finsetSum
  intro i hi
  exact continuousOn_const.mul
    (Complex.continuous_normSq.comp_continuousOn
      (mixed_coeff_continuous ν hν a z S T u p H hTS n k i))

/-- The exponential comparison starts strictly above a possibly positive
initial error. Compare from a positive time so no derivative at zero is needed. -/
private theorem positive_initial_fence
    {D : ℝ → ℝ} {C epsilon T : ℝ} (hT : 0 < T)
    (hC : 0 ≤ C) (hepsilon : 0 < epsilon)
    (hsmall : 2 * epsilon * Real.exp ((2 * C + 1) * T) ≤ 1)
    (hD : ContinuousOn D (Icc 0 T))
    (hinit : D 0 ≤ epsilon)
    (hguard : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt D d t ∧
      d ≤ C * (D t + (D t) ^ 3) + epsilon) :
    ∀ t ∈ Icc 0 T, D t ≤ 2 * epsilon * Real.exp ((2 * C + 1) * T) := by
  let B : ℝ → ℝ := fun t => 2 * epsilon * Real.exp ((2 * C + 1) * t)
  have hK : 0 ≤ 2 * C + 1 := by linarith
  have hBpos (t : ℝ) : 0 < B t := by
    dsimp [B]
    positivity
  have hBcont : Continuous B := by
    dsimp [B]
    fun_prop
  have hBupper : ∀ t ∈ Icc 0 T, B t ≤ 2 * epsilon * Real.exp ((2 * C + 1) * T) := by
    intro t ht
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
      (by positivity : 0 ≤ 2 * epsilon)
  have hBlower : ∀ t ∈ Icc 0 T, 2 * epsilon ≤ B t := by
    intro t ht
    have hexp : 1 ≤ Real.exp ((2 * C + 1) * t) := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (mul_nonneg hK ht.1))
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 2 * epsilon))
  have hstart : D 0 < B 0 :=
    (hinit.trans_lt (by linarith only [hepsilon] : epsilon < 2 * epsilon)).trans_le
      (hBlower 0 ⟨le_rfl, hT.le⟩)
  have hfence : ∀ t ∈ Icc 0 T, D t ≤ B t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact hstart.le
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hpair : ContinuousOn (fun s => (D s, B s)) (Icc 0 T) :=
      hD.prodMk hBcont.continuousOn
    have hnear : ∀ᶠ s in 𝓝[Icc 0 T] (0 : ℝ), D s < B s :=
      hpair 0 ⟨le_rfl, hT.le⟩
        (IsOpen.mem_nhds (isOpen_lt continuous_fst continuous_snd)
          hstart)
    have hnearGT : ∀ᶠ s in 𝓝[>] (0 : ℝ), D s < B s :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ⟨le_rfl, hT⟩) hnear
    obtain ⟨a, haD, ha⟩ := (hnearGT.and (Ioc_mem_nhdsGT htpos)).exists
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f' := deriv D) (B := B) (B' := fun r => (2 * C + 1) * B r)
      (hD.mono (fun s hs => ⟨ha.1.le.trans hs.1, hs.2.trans ht.2⟩))
      ?_ haD.le ?_ ?_ ⟨ha.2, le_rfl⟩
    · intro r hr
      obtain ⟨_, hr', _⟩ := hguard r ⟨ha.1.trans_le hr.1, hr.2.trans_le ht.2⟩
      exact hr'.differentiableAt.hasDerivAt.hasDerivWithinAt
    · intro r
      exact small_forcing_fence_hasDerivAt C epsilon r
    · intro r hr heq
      have hrio : r ∈ Ioo (0 : ℝ) T :=
        ⟨ha.1.trans_le hr.1, hr.2.trans_le ht.2⟩
      have hrcc : r ∈ Icc (0 : ℝ) T := ⟨hrio.1.le, hrio.2.le⟩
      have hunit : D r ≤ 1 := by
        rw [heq]
        exact (hBupper r hrcc).trans hsmall
      have hnonneg : 0 ≤ D r := by
        rw [heq]
        exact (hBpos r).le
      have hcube := cubic_le_self_of_mem_unit_interval hnonneg hunit
      have hlinear : C * (D r + (D r) ^ 3) ≤ 2 * C * D r := by
        linarith only [mul_nonneg hC (sub_nonneg.mpr hcube)]
      obtain ⟨d, hd, hrate⟩ := hguard r hrio
      have hlower := hBlower r hrcc
      rw [heq] at hlinear hrate
      rw [hd.deriv]
      linarith only [hrate, hlinear, hlower, hepsilon]
  intro t ht
  exact (hfence t ht).trans (hBupper t ht)

/-- For each tolerance the same cutoff threshold and H¹ error allowance
work for every perturbation of the projected initial state. The error
compares its Galerkin evolution with the fixed smooth front projected
at the same cutoff. -/
theorem slab_close (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (T : ℝ) (hT : 0 < T)
    (u : Velocity) (p : Pressure) (H : InitialClassicalFront ν (T + 1) a.val u p)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ b : SmoothDatum,
      coefficientDissipation (n + 1) (state ν hν b n 0 - state ν hν a n 0) ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T,
        coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν b u n t) ≤ ε := by
  obtain ⟨C, A, hC, _, hdiff⟩ :=
    mixed_error_differential ν hν a (T + 1) T u p H (lt_add_one T)
  let δ : ℝ := min ε 1 / (2 * Real.exp ((2 * C + 1) * T))
  have hδ : 0 < δ := div_pos (lt_min hε one_pos) (by positivity)
  have heq : 2 * δ * Real.exp ((2 * C + 1) * T) = min ε 1 := by
    rw [mul_comm (2 : ℝ) δ, mul_assoc]
    exact div_mul_cancel₀ _ (by positivity : 2 * Real.exp ((2 * C + 1) * T) ≠ 0)
  have hsmall : 2 * δ * Real.exp ((2 * C + 1) * T) ≤ 1 :=
    heq.trans_le (min_le_right _ _)
  have htail : ∀ᶠ n : ℕ in atTop, A / (((n + 1 : ℕ) : ℝ) ^ 2) < δ :=
    (forcing_div_nat_succ_sq_tendsto_zero A).eventually (Iio_mem_nhds hδ)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [htail] with n hn
  intro b hb
  have href : state ν hν a n 0 = cutoffCoeff (n + 1) (datumFourierCoeff (u 0)) := by
    apply sub_eq_zero.mp
    exact canonicalErrorCoeff_initial_front ν hν a (T + 1) u p H n
  have hinit : coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν b u n 0) ≤ δ := by
    rw [href] at hb
    exact hb
  have hc := mixed_error_continuous ν hν a b (T + 1) T u p H (lt_add_one T) n
  have hfence : ∀ t ∈ Icc (0 : ℝ) T,
      coefficientDissipation (n + 1) (canonicalErrorCoeff ν hν b u n t) ≤
        2 * δ * Real.exp ((2 * C + 1) * T) := by
    refine positive_initial_fence hT hC.le hδ hsmall hc hinit ?_
    intro s hs
    obtain ⟨d, hd, hrate⟩ := hdiff b n s hs
    exact ⟨d, hd, hrate.trans (add_le_add le_rfl hn.le)⟩
  intro t ht
  exact (hfence t ht).trans (heq.trans_le (min_le_left _ _))

/-- The uniform bound only needs a global solution for the center datum.
The perturbing datum is tested at the current cutoff. -/
theorem slab_stable (ν : ℝ) (hν : 0 < ν) (hnse : NSE_B ν) (a : SmoothDatum)
    (T : ℝ) (hT : 0 < T) :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ b : SmoothDatum,
      coefficientDissipation (n + 1) (state ν hν b n 0 - state ν hν a n 0) ≤ δ →
      ∀ t ∈ Icc (0 : ℝ) T, canonicalD ν hν b n t ≤ B := by
  obtain ⟨u, p, hu⟩ := hnse a.val a.property
  have H : InitialClassicalFront ν (T + 1) a.val u p :=
    global_smooth_to_initial_front ν (T + 1) a.val u p hu
  obtain ⟨δ, hδ, hclose⟩ := slab_close ν hν a T hT u p H 1 one_pos
  obtain ⟨K, _, hK⟩ :=
    initial_front_uniform_projected_dissipation ν (T + 1) a.val u p H T (lt_add_one T)
  refine ⟨δ, 2 * (1 + K), hδ, ?_⟩
  filter_upwards [hclose] with n hn
  intro b hb t ht
  have hbound := (canonical_enstrophy_le_error_plus_reference ν hν b u n t).trans
    (add_le_add (hn b hb t ht) (hK (n + 1) t ht))
  change canonicalD ν hν b n t / 2 ≤ 1 + K at hbound
  linarith only [hbound]

end T3Liouville.R89
end
