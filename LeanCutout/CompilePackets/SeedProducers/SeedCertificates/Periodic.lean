import Spine.Bridges.M9_4T
import NavierStokes.PeriodicPaperTheorem

namespace AttackOnStokes.Bridges.M9_4T

noncomputable section
open Set NavierStokes.PeriodicPaper NavierStokes.PeriodicLocalization
open NavierStokesR3.ParabolicScaling NavierStokes.ProblemStatement

private theorem force_interval {f : VelocityField}
    (hc : NavierStokesR3.ProblemStatement.CompactPositiveTimeSupport f) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∉ Icc a b, ∀ x, periodize f (t,x) = 0 := by
  let L : Set ℝ := Prod.fst '' tsupport f
  have hL : IsCompact L := hc.1.image continuous_fst
  by_cases hne : L.Nonempty
  · obtain ⟨a,ha,hle⟩ := hL.exists_isLeast hne
    obtain ⟨b,hb,hge⟩ := hL.exists_isGreatest hne
    have hpos : 0 < a := by
      obtain ⟨z,hz,rfl⟩ := ha
      exact (hc.2 hz).1
    refine ⟨a,b+1,hpos,by linarith [hle hb],?_⟩
    intro t ht x
    apply periodize_eq_zero_of_timeSlice
    intro y
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact ht ⟨hle ⟨(t,y),hz,rfl⟩,(hge ⟨(t,y),hz,rfl⟩).trans (by linarith)⟩
  · refine ⟨1,2,by norm_num,by norm_num,?_⟩
    intro t _ x
    apply periodize_eq_zero_of_timeSlice
    intro y
    exact image_eq_zero_of_notMem_tsupport (fun hz => hne ⟨t,⟨(t,y),hz,rfl⟩⟩)

private theorem compressed_rest {u : VelocityField} {p : PressureField} {l : ℝ} (hl : 1 < l)
    (rest : ∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space, u (t,x) = 0 ∧ p (t,x) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| ≤ ε → ∀ x,
      periodize (beforeOne (velocity l u)) (t,x) = 0 ∧
      periodize (beforeOne (pressure l p)) (t,x) = 0 := by
  let ε := min (1/2 : ℝ) ((l^2-1)/(2*l^2))
  have hlSq : 1 < l^2 := by nlinarith
  have hden : 0 < 2*l^2 := by linarith
  refine ⟨ε, lt_min (by norm_num) (div_pos (by linarith) hden),?_⟩
  intro t ht x
  have ht1 : t < 1 := ((le_abs_self t).trans (ht.trans (min_le_left _ _))).trans_lt (by norm_num)
  have ht' := (le_div_iff₀ hden).mp ((le_abs_self t).trans (ht.trans (min_le_right _ _)))
  have ht0 : clock l t ≤ 0 := by unfold clock; nlinarith
  constructor
  · apply periodize_eq_zero_of_timeSlice
    intro y
    rw [beforeOne_eq _ (z := (t,y)) ht1]
    change l • zeroBefore u (clock l t,l • y) = 0
    rw [zeroBefore_eq_zero_of_nonpos (z := (clock l t,l • y)) (fun s hs z => (rest s hs z).1) ht0,smul_zero]
  · apply periodize_eq_zero_of_timeSlice
    intro y
    rw [beforeOne_eq _ (z := (t,y)) ht1]
    change l^2 • zeroBefore p (clock l t,l • y) = 0
    rw [zeroBefore_eq_zero_of_nonpos (z := (clock l t,l • y)) (fun s hs z => (rest s hs z).2) ht0,smul_zero]

/-- The specific compressed and then periodized fields carry a positive gap
in their prescribed force and a two-sided interval of initial rest. -/
theorem pinnedProducer : ProducerStatement := by
  intro ν hν
  obtain ⟨u,p,f,K,hc,_,hr⟩ := NavierStokesR3.theorem_1_1_with_initial_rest ν hν
  obtain ⟨l,hl,hK,hu,hp,hf⟩ := exists_compression_scale hc
  have hcomp := compressedCandidate hc hr hl
  have hper := of_compact_candidate hcomp hK hu hp hf
  let w : Witness := ⟨periodize (beforeOne (velocity l u)), periodize (beforeOne (pressure l p)),
    periodize (force l f)⟩
  refine ⟨w, ⟨hper.velocity_smooth, hper.pressure_smooth, hper.force_smooth,
    hper.velocity_periodic, hper.pressure_periodic, hper.force_periodic,
    force_interval hcomp.force_support,compressed_rest hl hr,hper.divergence_free,
    hper.navier_stokes,hper.speed_unbounded⟩,?_⟩
  rintro ⟨v⟩
  apply hper.no_global_solution hν
  exact ⟨⟨v.velocity,v.pressure,v.velocity_smooth,v.pressure_smooth,v.velocity_periodic,
    v.pressure_periodic,v.zero_initial_velocity,v.divergence_free,v.navier_stokes⟩⟩

theorem pinnedConclusion : conclusion receivingContext := nativeConclusionOfProducer pinnedProducer

#print axioms pinnedConclusion
end
end AttackOnStokes.Bridges.M9_4T
