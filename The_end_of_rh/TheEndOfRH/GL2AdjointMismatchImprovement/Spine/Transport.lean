import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Comparison

/-! BX07. Regular positive averaging and an error tending to zero. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology

variable {ι α : Type*} {l : Filter α} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ}
  {N : (ι → ℝ) → α → ℝ}

structure Regular (l : Filter α) (T : (ℝ → ℝ) → α → ℝ) : Prop where
  mono : ∀ u v, (∀ t, u t ≤ v t) → ∀ᶠ z in l, T u z ≤ T v z
  limits : ∀ u c, Tendsto u atTop (𝓝 c) → Tendsto (T u) l (𝓝 c)

theorem transport [l.NeBot] (P : PositiveMean M) (h1 : Moment M (fun _ => 1) 1)
    {T : (ℝ → ℝ) → α → ℝ} (R : Regular l T)
    (error : ∀ f, InUnit f →
      Tendsto (fun z => N f z - T (fun X => M X f) z) l (𝓝 0)) :
    Transfer l M N := by
  have move (f : ι → ℝ) (hf : InUnit f) (g : ℝ → ℝ) (c : ℝ)
      (hg : Tendsto g atTop (𝓝 c)) :
      Tendsto (fun z => T g z + (N f z - T (fun X => M X f) z)) l (𝓝 c) := by
    simpa only [add_zero] using (R.limits g c hg).add (error f hf)
  constructor
  · intro f hf h
    obtain ⟨g,hg,hl⟩ := h
    let a := fun X => M X f
    let low := fun X => min (g X) (a X)
    let high := fun X => max (M X (fun _ => 1)) (a X)
    have hlow : Tendsto low atTop (𝓝 bound) :=
      hg.congr' (hl.mono fun X hX => (min_eq_left hX).symm)
    have hhigh : Tendsto high atTop (𝓝 1) := by
      unfold Moment at h1
      apply h1.congr'
      filter_upwards [P] with X hX
      exact (max_eq_left (hX f (fun _ => 1) (fun i => (hf i).2))).symm

    have hm : Minor l (N f) bound := by
      refine ⟨_,move f hf low _ hlow,?_⟩
      filter_upwards [R.mono low a (fun X => min_le_right _ _)] with z hz
      change T low z + (N f z - T a z) ≤ N f z
      linarith only [hz]
    refine hm.lower (move f hf high _ hhigh) ?_
    filter_upwards [R.mono a high (fun X => le_max_right _ _)] with z hz
    change N f z ≤ T high z + (N f z - T a z)
    linarith only [hz]
  · intro f hf c h
    apply (move f hf (fun X => M X f) c h).congr'
    exact Eventually.of_forall fun z => by ring

theorem transport_id (P : PositiveMean M) (h1 : Moment M (fun _ => 1) 1)
    {B : (ι → ℝ) → ℝ → ℝ}
    (error : ∀ f, InUnit f → Tendsto (fun X => B f X - M X f) atTop (𝓝 0)) :
    Transfer atTop M B :=
  transport P h1 (T := fun u => u)
    ⟨fun _ _ h => Eventually.of_forall h, fun _ _ h => h⟩ error

end GL2Improvement
end
