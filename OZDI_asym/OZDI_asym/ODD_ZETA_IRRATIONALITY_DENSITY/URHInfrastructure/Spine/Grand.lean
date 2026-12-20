import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProjectAttachment.Spine.Providers

/-!
Existing character, Euler and prefix infrastructure at one completed object.
Every declaration is generic in the marked predicate. No global selection
of arithmetic families is made here.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open Filter LanglandsAssembly TheEndOfRH
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open LanglandsAssembly.GrandRHCayleyGeometry LanglandsAssembly.GrandRHTaylorObstruction
open LanglandsAssembly.GrandRHPoleRegularization
open scoped Topology
open WX06 SelectedRealization ProjectAttachment GrandReadout

variable {Z : ℂ → Prop}

/-- For character objects the source and comparator coincide. -/
theorem character_test (P : CharacterPresentation Z) : GrandTest P.object := by
  refine Or.inl ⟨Z, P, match_of_primes P.object P.object
    (Eventually.of_forall fun _ _ => rfl) ⟨0, le_rfl, ?_⟩,
    fun _ => 1, fun _ _ => analyticAt_const, ?_⟩
  · intro p hp m hm
    simp
  · exact Eventually.of_forall fun s => (one_mul (P.object.factor s)).symm

/-- Only zeros strictly to the right of the line have to be read into V.
The readout includes exclusion of marks on and beyond the boundary at one. -/
def RightBranch (Z : ℂ → Prop) : Prop :=
  ∃ (V : WX01.EulerBranch) (n : ℕ) (T : Fin n → WX01.DirichletTwist),
    (∀ s, Z s → 1/2 < s.re → s.re < 1 ∧ V.value s = 0) ∧
    WX01.PrimeMatch V.coeff (CharacterPresentation.branch T).coeff 2

/-- The project character bound provides the comparator half of the tail estimate.
Good first powers suffice for comparison on the open right half-strip. -/
theorem rightBranch_of_primes (V : WX01.EulerBranch)
    {n : ℕ} (T : Fin n → WX01.DirichletTwist)
    (read : ∀ s, Z s → 1/2 < s.re → s.re < 1 ∧ V.value s = 0)
    (support : ∀ k, ¬ IsPrimePow k → V.coeff k = 0)
    (prime : ∀ᶠ p : ℕ in atTop, p.Prime →
      V.coeff p = (CharacterPresentation.branch T).coeff p)
    (C : ℝ) (hc : 0 ≤ C)
    (high : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 2 ≤ m → ‖V.coeff (p ^ m)‖ ≤ C) :
    RightBranch Z := by
  refine ⟨V, n, T, read, ?_⟩
  refine ⟨?_, ?_, ⟨C + n, by positivity, ?_⟩⟩
  · intro k hk
    by_contra hn
    apply hk
    rw [support k hn]
    change 0 = (∑ i, (T i).logCoeff) k
    rw [Finset.sum_apply]
    exact (Finset.sum_eq_zero fun i _ => (T i).linear.support k hn).symm
  · filter_upwards [prime] with p hp
    intro h m hm hm'
    have he : m = 1 := by omega
    rw [he, pow_one]
    exact hp h
  · intro p hp m hm
    exact (norm_sub_le _ _).trans (add_le_add (high p hp m hm)
      (CharacterPresentation.branch_bound T _ (pow_ne_zero m hp.ne_zero)))

theorem right_branch_line (a : GrandReadout.Completed Z) (h : RightBranch Z) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  obtain ⟨V, n, T, read, hp⟩ := h
  apply (a.completion.fe.reflectLeft a.completion.marks).iff_no_right.mpr
  intro s hs hr
  obtain ⟨hu, hz⟩ := read s hs hr
  have ht : InCriticalStrip s := ⟨by linarith, hu⟩
  have he := V.zero_iff (CharacterPresentation.branch T) hp ht (by decide)
    (by simpa using hr)
  obtain ⟨i, hi⟩ := (CharacterPresentation.branch_marks T s).mp ⟨ht, he.mp hz⟩
  have hl := (GrandReadout.Primitive.all_marks_iff.mpr literal_primitive)
    (T i).primitive (T i).shift s hi
  exact hr.ne hl.symm

theorem lower_line (a : GrandReadout.Completed Z) (p : Polar a) (h : Lower p.error) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  have h0 : (a.value ∘ primeCayley) 0 ≠ 0 := by
    simpa [Function.comp_apply, primeCayley] using a.at_three
  have hd := p.mellin.nonzero_of_lower h (analytic_disk a) h0
  apply (a.completion.fe.reflectLeft a.completion.marks).iff_no_right.mpr
  intro s hs hr
  apply hd (inversePrimeCayley s) (inversePrimeCayley_norm_lt_one s hr)
  rw [Function.comp_apply, primeCayley_inverse s hr]
  exact (a.marks s).mp hs

/-- Any of the four existing routes may be selected at each datum. -/
def ObjectTest (a : GrandReadout.Completed Z) : Prop :=
  Nonempty (CharacterPresentation Z) ∨ RightBranch Z ∨
    GrandTest a ∨ ∃ p : Polar a, Lower p.error

theorem ObjectTest.line {a : GrandReadout.Completed Z} (h : ObjectTest a) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  rcases h with present | he | hg | ⟨p, hp⟩
  · obtain ⟨P⟩ := present
    exact (character_test P).line
  · exact right_branch_line a he
  · exact hg.line
  · exact lower_line a p hp

theorem ObjectTest.of_even {a : GrandReadout.Completed Z} (p : Polar a)
    (h : EvenTest p.error) : ObjectTest a :=
  Or.inr (Or.inr (Or.inr ⟨p, lower_of_halfBound
    (even_halfBound (E := p.error) (partial_zero _) h)⟩))

/-- The sharp reconstruction input stays explicit. -/
theorem ObjectTest.of_span {a : GrandReadout.Completed Z} (p : Polar a)
    (cx : LanglandsAssembly.AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL)
    (span : EvenSpan p.error) : ObjectTest a :=
  ObjectTest.of_even p (CharacterSpan.small span cx)

#print axioms character_test
#print axioms rightBranch_of_primes
#print axioms right_branch_line
#print axioms lower_line
#print axioms ObjectTest.line
#print axioms ObjectTest.of_even
#print axioms ObjectTest.of_span

/-! The W18 row supplies a genuine Euler branch. -/

variable {A : Completions} {L : SelectedRealization.Label}

def branch_of_lift (v : SelectedRealization.Lift A L) : WX01.EulerBranch where
  value := v.row.standard
  coeff := (A v.g).coeff
  expansion := by
    refine ⟨(A v.g).expansion.unit_coeff, ?_⟩
    intro s hs
    obtain ⟨hc, he⟩ := (A v.g).expansion.right s hs
    exact ⟨hc, (v.series s hs).symm.trans he⟩
  strip := by
    intro s hs
    obtain ⟨p, hp, hol⟩ := v.row.regular
    exact hol.analyticOnNhd isOpen_compl_singleton s
      (show s ≠ p from fun e => hs.2.ne ((congrArg Complex.re e).trans hp))
  edge := by
    obtain ⟨p, _, hol⟩ := v.row.regular
    filter_upwards [eventually_gt_atTop p.im] with t ht
    exact hol.analyticOnNhd isOpen_compl_singleton (Complex.mk 1 t)
      (show Complex.mk 1 t ≠ p from fun e => ht.ne' (congrArg Complex.im e))

/-- The selected Euler log already supplies support. Only the boundary,
nonvanishing of the clearing factor and arithmetic comparisons remain. -/
theorem ObjectTest.of_lift (v : SelectedRealization.Lift A L)
    {n : ℕ} (T : Fin n → WX01.DirichletTwist)
    (edge : ∀ s : ℂ, s.re = 1 → (A v.g).value s ≠ 0)
    (clear : ∀ s : ℂ, 1/2 < s.re → s.re < 1 → v.B s ≠ 0)
    (prime : ∀ᶠ p : ℕ in atTop, p.Prime →
      (A v.g).coeff p = (CharacterPresentation.branch T).coeff p)
    (C : ℝ) (hc : 0 ≤ C)
    (high : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 2 ≤ m → ‖(A v.g).coeff (p ^ m)‖ ≤ C) :
    ObjectTest (A v.g) := by
  refine Or.inr (Or.inl (rightBranch_of_primes (branch_of_lift v) T ?_ ?_ prime C hc high))
  · intro s hs hr
    have hz := ((A v.g).marks s).mp hs
    have hu : s.re < 1 := by
      rcases lt_trichotomy s.re 1 with h | h | h
      · exact h
      · exact (edge s h hz).elim
      · exact ((A v.g).nonzero h hz).elim
    have ht := v.strip s ⟨by linarith, hu⟩
    unfold SelectedRealization.Lift.T at ht
    rw [hz, mul_zero] at ht
    exact ⟨hu, (mul_eq_zero.mp ht.symm).resolve_left (clear s hr hu)⟩
  · intro k hn
    by_contra h
    exact hn ((A v.g).support k h)

#print axioms ObjectTest.of_lift


end Secondgen.Admission.OddURH.Infrastructure

end
