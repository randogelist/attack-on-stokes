import PNorm.SCBAnalysis.Spine.Visits
import PNorm.SCBAnalysis.Spine.Descent

/-! Quantifier extraction, then the common arithmetic conclusion. -/
noncomputable section
set_option autoImplicit false
namespace PNorm.SCBAnalysis

theorem fixed_member (s : Finset ℕ) (R : ℕ → ℕ → Prop)
    (hu : ∀ D : ℕ, ∃ d ≥ D, ∃ M ∈ s, R M d) :
    ∃ M ∈ s, ∀ D : ℕ, ∃ d ≥ D, R M d := by
  revert hu
  induction s using Finset.induction_on with
  | empty =>
    intro hu
    obtain ⟨_, _, _, h, _⟩ := hu 0
    simp at h
  | @insert a s _ ih =>
    intro hu
    by_cases ha : ∀ D : ℕ, ∃ d ≥ D, R a d
    · exact ⟨a, Finset.mem_insert_self _ _, ha⟩
    have htail : ∀ D : ℕ, ∃ d ≥ D, ∃ M ∈ s, R M d := by
      intro D
      by_contra hn
      apply ha
      intro L
      obtain ⟨d, hd, M, hm, hv⟩ := hu (max D L)
      rcases Finset.mem_insert.mp hm with he | hs
      · subst M
        exact ⟨d, (le_max_right _ _).trans hd, hv⟩
      · exact (hn ⟨d, (le_max_left _ _).trans hd, M, hs, hv⟩).elim
    obtain ⟨M, hm, h⟩ := ih htail
    exact ⟨M, Finset.mem_insert_of_mem hm, h⟩

/-- A fixed image is chosen before both lower bounds. No monotonicity
of the cutoff budget function is needed to force unbounded cutoffs. -/
theorem Transport.fixed76 {S : Spectrum} {T : Trace} {B : Accounting S}
    (h : Transport S T B) (hp : S.passesOften) : T.fixedVisits S := by
  obtain ⟨C, hc, hpass⟩ := hp
  obtain ⟨D₀, hlate⟩ := h.late243 hc
  have hh : ∀ D : ℕ, ∃ d ≥ D, ∃ M ∈ S.cones.biUnion S.charts,
      ∃ n, T.visit S M d n := by
    intro D
    obtain ⟨d, hd, hp'⟩ := hpass (max D D₀)
    exact ⟨d, (le_max_left _ _).trans hd, hlate d ((le_max_right _ _).trans hd) hp'⟩
  obtain ⟨M, hM, hm⟩ := fixed_member (S.cones.biUnion S.charts)
    (fun M d => ∃ n, T.visit S M d n) hh
  refine ⟨M, hM, ?_⟩
  intro D N
  let L := (Finset.range N).sup T.budget
  obtain ⟨d, hd, n, hn⟩ := hm (max D (L + 1))
  refine ⟨d, (le_max_left _ _).trans hd, n, ?_, hn⟩
  by_contra hsmall
  have hle : T.budget n ≤ L :=
    Finset.le_sup (f := T.budget) (Finset.mem_range.mpr (lt_of_not_ge hsmall))
  have hlt : L < d := (le_max_right D (L + 1)).trans hd
  exact (not_lt_of_ge (hn.1.ge.trans hle)) hlt

def Escapes (S : Spectrum) : Prop :=
  ∀ D : ℕ, ∃ d ≥ D, ∃ x y, Miss S.verify S.answers d x y

theorem Trace.escapes {T : Trace} {S : Spectrum} (hv : T.fixedVisits S) :
    Escapes S := by
  obtain ⟨M, _, hM⟩ := hv
  intro D
  obtain ⟨d, hd, n, _, _, P, _, a, _, _, k, _, hm, _⟩ := hM D 0
  exact ⟨d, hd, S.row (S.image M k), S.cert (S.image M k), hm⟩

theorem Transport.no_solver {S : Spectrum} {T : Trace} {B : Accounting S}
    (h : Transport S T B) (hp : S.passesOften) :
    ¬ ∃ j, Solves S.verify S.answers j :=
  no_solver_of_misses (Trace.escapes (h.fixed76 hp))

/-- The arithmetic series conclusion alone admits a second route.
This extra premise only concerns the mass of one cone and a large
dyadic level on each sufficiently late budget. -/
def PositiveShell (S : Spectrum) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ d₀ : ℕ, ∀ d ≥ d₀,
    ∃ P ∈ S.shells d, ∃ a ∈ S.cones, ∃ Y : ℝ,
      (∃ j : ℕ, Y = (2 : ℝ)^j) ∧ 0 < S.sampleCount P Y ∧
      Y / (2 * (P : ℝ)) ≤ S.mean a P (fun _ => 1) ∧ C * q d ^ 2 < Y

theorem escapes_of_positive_shell {S : Spectrum} (hs : PositiveShell S)
    (hp : S.passesOften) : Escapes S := by
  obtain ⟨C, hc, hpass⟩ := hp
  obtain ⟨d₀, hlate⟩ := hs C hc
  intro D
  obtain ⟨d, hd, h⟩ := hpass (max D d₀)
  obtain ⟨P, hm, a, ha, Y, hy, hn, hmass, hbig⟩ := hlate d ((le_max_right _ _).trans hd)
  obtain ⟨k, _, M, _, hmiss⟩ := S.exists_selected_of_pass h hm hn ha hmass hy hbig
  exact ⟨d, (le_max_left _ _).trans hd, S.row (S.image M k), S.cert (S.image M k), hmiss⟩

/-- The weighted code series at the end of the analytical route. -/
theorem Transport.alpha_zero {S : Spectrum} {T : Trace} {B : Accounting S}
    (h : Transport S T B) (hp : S.passesOften) {Correct : ℕ → Prop}
    (compile : ∀ w, Correct w → ∃ j, Solves S.verify S.answers j) :
    alpha Correct = 0 :=
  alpha_eq_zero_of_misses compile (Trace.escapes (h.fixed76 hp))

end PNorm.SCBAnalysis
end
