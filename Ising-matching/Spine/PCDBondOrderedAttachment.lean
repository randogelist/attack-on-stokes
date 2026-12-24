import Spine.OrderedRootCapstone
import Spine.BondSimpleRoot
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
PCD donor attachment: separate the volume and crossing-level indices.
This module is PreLean source, not a fresh kernel/CI receipt.

The ordered limit avoids a *diagonal* quantitative sharpness assumption.
A physical identification of the infinite-volume observable still has to
be supplied. No assertion concerning physical q=2 is made here.
-/
open Set Filter Topology
namespace IsingMatching

noncomputable def pcdBoxInf (W : ℕ → ℝ → ℝ) (p : ℝ) : ℝ :=
  ⨅ n : ℕ, W n p

/-- Scalar reuse of the ordered-root interface. The dummy d,q arguments are
not an assertion that the same finite graph represents all d and q. -/
noncomputable def pcdBoxRoot (W : ℕ → ℝ → ℝ) (n j : ℕ) : ℝ :=
  orderedRoot (fun _ _ => W) 3 1 n j

noncomputable def pcdOrderedValue (W : ℕ → ℝ → ℝ) : ℝ :=
  OrderedSolution (fun _ _ => W) 3 1

theorem PCD_BOX_ROOT_SPEC (W : ℕ → ℝ → ℝ)
    (hc : ∀ n, ContinuousOn (W n) (Icc 0 1))
    (hm : ∀ n, StrictMonoOn (W n) (Icc 0 1))
    (h0 : ∀ n, W n 0 = 0) (h1 : ∀ n, W n 1 = 1)
    (n j : ℕ) :
    pcdBoxRoot W n j ∈ Icc 0 1 ∧
    W n (pcdBoxRoot W n j) = orderedLevel j ∧
    ∀ p ∈ Icc (0 : ℝ) 1,
      (pcdBoxRoot W n j ≤ p ↔ orderedLevel j ≤ W n p) := by
  obtain ⟨r, hr, hroot⟩ :=
    IsingCriticality.finiteRoot_exists (W n) j (hc n) (h0 n) (h1 n)
  have he : W n r = orderedLevel j := by
    simpa [IsingCriticality.rootLevel, orderedLevel] using hroot
  let S := {p : ℝ | p ∈ Icc 0 1 ∧ orderedLevel j ≤ W n p}
  have hrS : r ∈ S := ⟨hr, he.ge⟩
  have hb : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have hqr : pcdBoxRoot W n j = r := by
    change sInf S = r
    apply le_antisymm (csInf_le hb hrS)
    apply le_csInf ⟨r, hrS⟩
    intro x hx
    by_contra hn
    have hlt : x < r := lt_of_not_ge hn
    have hwr := hm n hx.1 hr hlt
    rw [he] at hwr
    exact (not_lt_of_ge hx.2) hwr
  rw [hqr]
  refine ⟨hr, he, ?_⟩
  intro p hp
  constructor
  · intro h
    rw [← he]
    exact (hm n).monotoneOn hr hp h
  · intro h
    by_contra hn
    have hh := hm n hp hr (lt_of_not_ge hn)
    rw [he] at hh
    exact (not_lt_of_ge h) hh

theorem PCD_BOX_NONNEG (W : ℕ → ℝ → ℝ)
    (hm : ∀ n, StrictMonoOn (W n) (Icc 0 1))
    (h0 : ∀ n, W n 0 = 0) (n : ℕ) (p : ℝ)
    (hp : p ∈ Icc 0 1) : 0 ≤ W n p := by
  have h := (hm n).monotoneOn (by norm_num : (0 : ℝ) ∈ Icc 0 1) hp hp.1
  simpa only [h0 n] using h

theorem PCD_ORDERED_BOX_BACKEND (W : ℕ → ℝ → ℝ)
    (hc : ∀ n, ContinuousOn (W n) (Icc 0 1))
    (hm : ∀ n, StrictMonoOn (W n) (Icc 0 1))
    (h0 : ∀ n, W n 0 = 0) (h1 : ∀ n, W n 1 = 1) :
    OrderedBackend (fun _ _ => pcdBoxInf W) (fun _ _ => W) := by
  constructor
  · intro d q hd n j
    exact (PCD_BOX_ROOT_SPEC W hc hm h0 h1 n j).1
  · intro d q hd n j p hp
    exact (PCD_BOX_ROOT_SPEC W hc hm h0 h1 n j).2.2 p hp
  · intro d q hd p hp
    rfl
  · intro d q hd n p hp
    exact PCD_BOX_NONNEG W hm h0 n p hp

/-- The order of limits (first volume, then level) eliminates diagonal decay. -/
theorem PCD_ORDERED_BOX_IDENTIFICATION (W : ℕ → ℝ → ℝ)
    (hc : ∀ n, ContinuousOn (W n) (Icc 0 1))
    (hm : ∀ n, StrictMonoOn (W n) (Icc 0 1))
    (h0 : ∀ n, W n 0 = 0) (h1 : ∀ n, W n 1 = 1) :
    pcdOrderedValue W = IsingCriticality.pcInf (pcdBoxInf W) := by
  exact ORDERED_ROOT_IDENTIFICATION
    (PCD_ORDERED_BOX_BACKEND W hc hm h0 h1) 3 1 (by norm_num [Admissible])

theorem PCD_BOX_INF_MONO (W : ℕ → ℝ → ℝ)
    (hm : ∀ n, StrictMonoOn (W n) (Icc 0 1))
    (h0 : ∀ n, W n 0 = 0) :
    MonotoneOn (pcdBoxInf W) (Icc 0 1) := by
  intro a ha b hb hab
  unfold pcdBoxInf
  exact ciInf_mono ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact PCD_BOX_NONNEG W hm h0 n a ha⟩
    (fun n => (hm n).monotoneOn ha hb hab)

theorem PCD_BOX_INF_NONNEG (W : ℕ → ℝ → ℝ)
    (hm : ∀ n, StrictMonoOn (W n) (Icc 0 1))
    (h0 : ∀ n, W n 0 = 0) (p : ℝ) (hp : p ∈ Icc 0 1) :
    0 ≤ pcdBoxInf W p := by
  unfold pcdBoxInf
  exact le_ciInf (fun n => PCD_BOX_NONNEG W hm h0 n p hp)

/-- Equality of the positive-set infimum and zero-set supremum needs
no interior-threshold bound and no decay estimate. -/
theorem PCD_INF_EQ_EXTERNAL_BOND (theta : ℝ → ℝ)
    (hm : MonotoneOn theta (Icc 0 1))
    (hn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ theta p)
    (h0 : theta 0 = 0) (h1 : theta 1 = 1) :
    IsingCriticality.pcInf theta = externalBond theta := by
  let S := {p : ℝ | p ∈ Icc 0 1 ∧ theta p = 0}
  have hs : S.Nonempty := ⟨0, by norm_num, h0⟩
  have hb : BddAbove S := ⟨1, fun _ hp => hp.1.2⟩
  have hne : {p : ℝ | p ∈ Icc 0 1 ∧ 0 < theta p}.Nonempty :=
    ⟨1, by norm_num, by rw [h1]; norm_num⟩
  have hsup0 : 0 ≤ sSup S := le_csSup hb ⟨by norm_num, h0⟩
  have hpc1 : IsingCriticality.pcInf theta ≤ 1 :=
    IsingCriticality.pcInf_le_of_positive theta (by norm_num) (by rw [h1]; norm_num)
  change IsingCriticality.pcInf theta = sSup S
  apply le_antisymm
  · by_contra hh
    have hlt : sSup S < IsingCriticality.pcInf theta := lt_of_not_ge hh
    let p := (sSup S + IsingCriticality.pcInf theta) / 2
    have hp : p ∈ Icc (0 : ℝ) 1 := by
      constructor <;> dsimp [p] <;> linarith
    have hz := IsingCriticality.theta_zero_below_pcInf theta hp (hn p hp)
      (show p < IsingCriticality.pcInf theta by dsimp [p]; linarith)
    have hle : p ≤ sSup S := le_csSup hb ⟨hp, hz⟩
    dsimp [p] at hle
    linarith
  · apply csSup_le hs
    intro p hp
    by_contra hh
    have hpos := IsingCriticality.theta_positive_above_pcInf theta hm hne hp.1
      (lt_of_not_ge hh)
    rw [hp.2] at hpos
    exact (lt_irrefl 0) hpos

noncomputable abbrev pcdBondBoxes : ℕ → ℝ → ℝ := fun n => bondW (n+1)

theorem PCD_BOND_STRICT (n : ℕ) : StrictMonoOn (pcdBondBoxes n) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (BOND_OBSERVABLE_CONTINUOUS (n+1)).continuousOn
  intro p hp
  rw [interior_Icc] at hp
  exact BOND_DERIVATIVE_POS (n+1) (by omega) p hp

theorem PCD_BOND_ALL_LEVELS (n j : ℕ) :
    pcdBoxRoot pcdBondBoxes n j ∈ Icc 0 1 ∧
    pcdBondBoxes n (pcdBoxRoot pcdBondBoxes n j) = orderedLevel j ∧
    ∀ p ∈ Icc (0 : ℝ) 1,
      (pcdBoxRoot pcdBondBoxes n j ≤ p ↔ orderedLevel j ≤ pcdBondBoxes n p) :=
  PCD_BOX_ROOT_SPEC pcdBondBoxes
    (fun n => (BOND_OBSERVABLE_CONTINUOUS (n+1)).continuousOn)
    PCD_BOND_STRICT (fun n => BOND_ZERO (n+1) (by omega)) (fun n => BOND_ONE (n+1)) n j

/-- Unconditional ordered identification of the *explicit box model*,
relative only to the proved finite source, not to an arbitrary external measure. -/
theorem PCD_BOND_ORDERED_MODEL :
    pcdOrderedValue pcdBondBoxes = externalBond (pcdBoxInf pcdBondBoxes) := by
  have h0 : ∀ n, pcdBondBoxes n 0 = 0 := fun n => BOND_ZERO (n+1) (by omega)
  have h1 : ∀ n, pcdBondBoxes n 1 = 1 := fun n => BOND_ONE (n+1)
  apply (PCD_ORDERED_BOX_IDENTIFICATION pcdBondBoxes
    (fun n => (BOND_OBSERVABLE_CONTINUOUS (n+1)).continuousOn)
    PCD_BOND_STRICT h0 h1).trans
  apply PCD_INF_EQ_EXTERNAL_BOND (pcdBoxInf pcdBondBoxes)
    (PCD_BOX_INF_MONO pcdBondBoxes PCD_BOND_STRICT h0)
    (PCD_BOX_INF_NONNEG pcdBondBoxes PCD_BOND_STRICT h0)
  · simp [pcdBoxInf, h0]
  · simp [pcdBoxInf, h1]

/-- Exactly the physical bond receiver, reducing the attachment to equality
of the one-arm observable on the unit interval (not a diagonal rate). -/
theorem PCD_BOND_ORDERED_REMOTE (bondTheta : ℝ → ℝ)
    (hphysical : ∀ p ∈ Icc (0 : ℝ) 1,
      bondTheta p = pcdBoxInf pcdBondBoxes p) :
    pcdOrderedValue pcdBondBoxes = externalBond bondTheta := by
  rw [PCD_BOND_ORDERED_MODEL]
  unfold externalBond
  congr 1
  ext p
  constructor
  · rintro ⟨hp, hz⟩
    exact ⟨hp, (hphysical p hp).trans hz⟩
  · rintro ⟨hp, hz⟩
    exact ⟨hp, (hphysical p hp).symm.trans hz⟩

/-- The independent finite-volume and reciprocal-level polynomial.
On the diagonal j=n this is the existing bondF (n+1). -/
noncomputable def pcdBondOrderedF (n j : ℕ) (v : ℝ) : ℝ :=
  ((j : ℝ)+2) * bondC (n+1) v - bondZ (n+1) v

noncomputable def pcdBondOrderedActivity (n j : ℕ) : ℝ :=
  IsingCriticality.activityOfProbability (pcdBoxRoot pcdBondBoxes n j)

theorem PCD_BOND_ORDERED_ROOT_INTERIOR (n j : ℕ) :
    pcdBoxRoot pcdBondBoxes n j ∈ Ioo (0 : ℝ) 1 := by
  have hs := PCD_BOND_ALL_LEVELS n j
  have hl0 : 0 < orderedLevel j := by unfold orderedLevel; positivity
  have hl1 : orderedLevel j < 1 := by
    unfold orderedLevel
    have hj : 0 ≤ (j : ℝ) := by positivity
    apply (div_lt_iff₀ (by positivity : 0 < (j : ℝ)+2)).mpr
    linarith
  constructor
  · by_contra hn
    have h : pcdBoxRoot pcdBondBoxes n j = 0 :=
      le_antisymm (le_of_not_gt hn) hs.1.1
    have he := hs.2.1
    rw [h] at he
    change bondW (n+1) 0 = orderedLevel j at he
    rw [BOND_ZERO (n+1) (by omega)] at he
    linarith
  · by_contra hn
    have h : pcdBoxRoot pcdBondBoxes n j = 1 :=
      le_antisymm hs.1.2 (le_of_not_gt hn)
    have he := hs.2.1
    rw [h] at he
    change bondW (n+1) 1 = orderedLevel j at he
    rw [BOND_ONE] at he
    linarith

theorem PCD_BOND_ORDERED_ACTIVITY_POS (n j : ℕ) :
    0 < pcdBondOrderedActivity n j := by
  unfold pcdBondOrderedActivity IsingCriticality.activityOfProbability
  exact div_pos (PCD_BOND_ORDERED_ROOT_INTERIOR n j).1
    (sub_pos.mpr (PCD_BOND_ORDERED_ROOT_INTERIOR n j).2)

theorem PCD_BOND_ORDERED_ACTIVITY_INVERSE (n j : ℕ) :
    IsingCriticality.probabilityOfActivity (pcdBondOrderedActivity n j) =
      pcdBoxRoot pcdBondBoxes n j :=
  IsingCriticality.probability_activity_inverse (PCD_BOND_ORDERED_ROOT_INTERIOR n j).2

theorem PCD_BOND_ORDERED_ACTIVITY_ROOT (n j : ℕ) :
    pcdBondOrderedF n j (pcdBondOrderedActivity n j) = 0 := by
  let v := pcdBondOrderedActivity n j
  have hv := (PCD_BOND_ORDERED_ACTIVITY_POS n j).le
  have hc := BOND_ACTIVITY_COORDINATE (n+1) v hv
  have hi : IsingCriticality.probabilityOfActivity v = pcdBoxRoot pcdBondBoxes n j :=
    PCD_BOND_ORDERED_ACTIVITY_INVERSE n j
  rw [hi] at hc
  change pcdBondBoxes n (pcdBoxRoot pcdBondBoxes n j) = _ at hc
  rw [(PCD_BOND_ALL_LEVELS n j).2.1] at hc
  unfold orderedLevel at hc
  have hz := ne_of_gt (BOND_PARTITION_POS (n+1) v hv)
  have he := (div_eq_div_iff (by positivity : (j : ℝ)+2 ≠ 0) hz).mp hc
  unfold pcdBondOrderedF
  nlinarith

/-- Rational polynomial for the same two independent indices. -/
noncomputable def pcdBondOrderedPolynomial (n j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((j : ℚ)+2) * bondCPolynomial (n+1) - bondZPolynomial (n+1)

theorem PCD_BOND_ORDERED_POLYNOMIAL_EVAL (n j : ℕ) (v : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) v (pcdBondOrderedPolynomial n j) =
      pcdBondOrderedF n j v := by
  simp [pcdBondOrderedPolynomial, pcdBondOrderedF,
    BOND_C_POLYNOMIAL_EVAL, BOND_Z_POLYNOMIAL_EVAL]

theorem PCD_BOND_ORDERED_RATIONAL_ROOT (n j : ℕ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) (pcdBondOrderedActivity n j)
      (pcdBondOrderedPolynomial n j) = 0 := by
  rw [PCD_BOND_ORDERED_POLYNOMIAL_EVAL, PCD_BOND_ORDERED_ACTIVITY_ROOT]

theorem PCD_BOND_ORDERED_DIAGONAL (n : ℕ) :
    pcdBoxRoot pcdBondBoxes n n = selectedBondRoot n := by
  apply BOND_FINITE_ROOT_UNIQUE n (PCD_BOND_STRICT n)
    (PCD_BOND_ALL_LEVELS n n).1
    ⟨(selectedBondRoot_mem n).1.le, (selectedBondRoot_mem n).2.le⟩
  · exact (PCD_BOND_ALL_LEVELS n n).2.1
  · exact selectedBondRoot_spec n

theorem PCD_BOND_ORDERED_F_DIAGONAL (n : ℕ) :
    pcdBondOrderedF n n = bondF (n+1) := by
  funext v
  unfold pcdBondOrderedF bondF
  push_cast; ring

noncomputable def pcdBondOrderedH (n j : ℕ) (v : ℝ) : ℝ :=
  ((j : ℝ)+2) * bondW (n+1) (IsingCriticality.probabilityOfActivity v) - 1

theorem PCD_BOND_ORDERED_FACTORIZATION (n j : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    pcdBondOrderedF n j v = bondZ (n+1) v * pcdBondOrderedH n j v := by
  unfold pcdBondOrderedF pcdBondOrderedH
  rw [BOND_ACTIVITY_COORDINATE (n+1) v hv]
  have hz := ne_of_gt (BOND_PARTITION_POS (n+1) v hv)
  field_simp

theorem PCD_BOND_ORDERED_H_ZERO (n j : ℕ) :
    pcdBondOrderedH n j (pcdBondOrderedActivity n j) = 0 := by
  have h := PCD_BOND_ORDERED_FACTORIZATION n j (pcdBondOrderedActivity n j)
    (PCD_BOND_ORDERED_ACTIVITY_POS n j).le
  rw [PCD_BOND_ORDERED_ACTIVITY_ROOT] at h
  have hz := BOND_PARTITION_POS (n+1) (pcdBondOrderedActivity n j)
    (PCD_BOND_ORDERED_ACTIVITY_POS n j).le
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hz)

/-- Generalize the existing finite simple-root proof from the diagonal
to every independent volume/crossing level. -/
theorem PCD_BOND_ORDERED_SIMPLE_ROOT (n j : ℕ) :
    0 < deriv (pcdBondOrderedF n j) (pcdBondOrderedActivity n j) := by
  let v := pcdBondOrderedActivity n j
  have hv : 0 < v := PCD_BOND_ORDERED_ACTIVITY_POS n j
  have hp : IsingCriticality.probabilityOfActivity v ∈ Ioo (0 : ℝ) 1 :=
    ⟨IsingCriticality.probabilityOfActivity_pos hv,
      (IsingCriticality.probabilityOfActivity_mem_Ico hv.le).2⟩
  have hw := BOND_W_DIFFERENTIABLE_AT (n+1) _ ⟨hp.1.le, hp.2.le⟩
  have hwpos := BOND_DERIVATIVE_POS (n+1) (by omega) _ hp
  have hc := hw.hasDerivAt.comp v (BOND_ACTIVITY_DERIV v hv)
  have hh : HasDerivAt (pcdBondOrderedH n j)
      (((j : ℝ)+2) * (deriv (bondW (n+1)) (IsingCriticality.probabilityOfActivity v) *
        (1/(1+v)^2))) v := by
    unfold pcdBondOrderedH
    have hm := hc.const_mul ((j : ℝ)+2)
    have hk := hasDerivAt_const v (1 : ℝ)
    convert HasDerivAt.sub hm hk using 1 <;> first | rfl | ring
  have hz : DifferentiableAt ℝ (bondZ (n+1)) v := by
    unfold bondZ
    fun_prop
  have hprod := hz.hasDerivAt.mul hh
  have hzero : pcdBondOrderedH n j v = 0 := PCD_BOND_ORDERED_H_ZERO n j
  rw [hzero, mul_zero, zero_add] at hprod
  have hf := hprod.congr_of_eventuallyEq
    (show pcdBondOrderedF n j =ᶠ[𝓝 v]
      (fun x => bondZ (n+1) x * pcdBondOrderedH n j x) from by
        filter_upwards [Ioi_mem_nhds hv] with x hx
        exact PCD_BOND_ORDERED_FACTORIZATION n j x hx.le)
  change 0 < deriv (pcdBondOrderedF n j) v
  rw [hf.deriv]
  have hzpos := BOND_PARTITION_POS (n+1) v hv.le
  positivity

/-- Terminal receiver for a family of complex analytical branches. The
construction of those branches is a separate finite inverse problem. -/
noncomputable def pcdBondOrderedGValue (Phi : ℕ → ℕ → ℂ → ℂ) : ℝ :=
  ⨅ j : ℕ, ⨆ n : ℕ, IsingCriticality.probabilityOfActivity ((Phi n j 1).re)

theorem PCD_BOND_ORDERED_G_TERMINAL (Phi : ℕ → ℕ → ℂ → ℂ)
    (hterminal : ∀ n j, Phi n j 1 = (pcdBondOrderedActivity n j : ℂ)) :
    pcdBondOrderedGValue Phi = pcdOrderedValue pcdBondBoxes := by
  have he : ∀ n j, IsingCriticality.probabilityOfActivity ((Phi n j 1).re) =
      pcdBoxRoot pcdBondBoxes n j := by
    intro n j
    rw [hterminal n j, Complex.ofReal_re, PCD_BOND_ORDERED_ACTIVITY_INVERSE]
  change (⨅ j : ℕ, ⨆ n : ℕ, IsingCriticality.probabilityOfActivity ((Phi n j 1).re)) =
    (⨅ j : ℕ, ⨆ n : ℕ, pcdBoxRoot pcdBondBoxes n j)
  simp_rw [he]

theorem PCD_BOND_ORDERED_G_REMOTE (Phi : ℕ → ℕ → ℂ → ℂ)
    (hterminal : ∀ n j, Phi n j 1 = (pcdBondOrderedActivity n j : ℂ))
    (bondTheta : ℝ → ℝ)
    (hphysical : ∀ p ∈ Icc (0 : ℝ) 1,
      bondTheta p = pcdBoxInf pcdBondBoxes p) :
    pcdBondOrderedGValue Phi = externalBond bondTheta :=
  (PCD_BOND_ORDERED_G_TERMINAL Phi hterminal).trans
    (PCD_BOND_ORDERED_REMOTE bondTheta hphysical)

end IsingMatching


namespace IsingMatching
open Set

/-- BX14: canonical finite-box infimum properties, without physical premises. -/
theorem PC31_BOX_INF_PROPERTIES :
    MonotoneOn (pcdBoxInf pcdBondBoxes) (Icc 0 1) ∧
    pcdBoxInf pcdBondBoxes 0 = 0 ∧
    pcdBoxInf pcdBondBoxes 1 = 1 ∧
    (∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ pcdBoxInf pcdBondBoxes p) ∧
    (∀ n p, p ∈ Icc (0 : ℝ) 1 → pcdBoxInf pcdBondBoxes p ≤ bondW (n+1) p) ∧
    IsingCriticality.pcInf (pcdBoxInf pcdBondBoxes) ∈ Icc 0 1 := by
  have h0 : ∀ n, pcdBondBoxes n 0 = 0 := fun n => BOND_ZERO (n+1) (by omega)
  have h1 : ∀ n, pcdBondBoxes n 1 = 1 := fun n => BOND_ONE (n+1)
  have hz : pcdBoxInf pcdBondBoxes 0 = 0 := by simp [pcdBoxInf, h0]
  have ho : pcdBoxInf pcdBondBoxes 1 = 1 := by simp [pcdBoxInf, h1]
  refine ⟨PCD_BOX_INF_MONO pcdBondBoxes PCD_BOND_STRICT h0, hz, ho,
    PCD_BOX_INF_NONNEG pcdBondBoxes PCD_BOND_STRICT h0, ?_, ?_⟩
  · intro n p hp
    unfold pcdBoxInf
    exact ciInf_le ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact PCD_BOX_NONNEG pcdBondBoxes PCD_BOND_STRICT h0 k p hp⟩ n
  · constructor
    · unfold IsingCriticality.pcInf
      apply le_csInf
      · exact ⟨1, by norm_num, by rw [ho]; norm_num⟩
      · intro p hp
        exact hp.1.1
    · exact IsingCriticality.pcInf_le_of_positive (pcdBoxInf pcdBondBoxes)
        (by norm_num) (by rw [ho]; norm_num)

end IsingMatching
