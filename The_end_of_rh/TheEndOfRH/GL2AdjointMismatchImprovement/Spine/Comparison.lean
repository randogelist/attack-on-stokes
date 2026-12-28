import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Equal
import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Boundary

/-! The two minorants apply to the full prime-power average. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology

variable {ι α : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ} {s : Prop}

def PositiveMean (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ᶠ X in atTop, ∀ f g : ι → ℝ, (∀ i, f i ≤ g i) → M X f ≤ M X g

def Minor (l : Filter α) (D : α → ℝ) (c : ℝ) : Prop :=
  ∃ g : α → ℝ, Tendsto g l (𝓝 c) ∧ ∀ᶠ t in l, g t ≤ D t

theorem Minor.lower {l : Filter α} [l.NeBot] {D U : α → ℝ} {c : ℝ}
    (h : Minor l D c) (hu : Tendsto U l (𝓝 1)) (hdu : ∀ᶠ t in l, D t ≤ U t) :
    c ≤ liminf D l := by
  obtain ⟨g,hg,he⟩ := h
  have hb := hu.isBoundedUnder_le.mono_le hdu
  calc
    c = liminf g l := hg.liminf_eq.symm
    _ ≤ liminf D l := liminf_le_liminf he hg.isBoundedUnder_ge hb.isCoboundedUnder_ge

theorem certificate {f D : ι → ℝ} {m k c : ℝ}
    (P : PositiveMean M) (h : Moment M f m) (hk : 0 < k)
    (e : m/k = c) (hle : ∀ i, f i ≤ k * D i) :
    Minor atTop (fun X => M X D) c := by
  unfold Moment at h
  refine ⟨fun X => M X f / k, by rw [← e]; exact h.div_const k, ?_⟩
  filter_upwards [P] with X hX
  apply (div_le_iff₀ hk).mpr
  have hh := hX f (k • D) hle
  rw [map_smul, smul_eq_mul, mul_comm k] at hh
  exact hh

theorem BX04 (H : TraceLaws x y False) (G : GramAt M x y False)
    (P : PositiveMean M) :
    (549:ℝ)/2018 ≤ liminf (fun X => M X (fun i => mismatch (x i) (y i))) atTop := by
  have h : Minor atTop (fun X => M X (fun i => mismatch (x i) (y i))) (549/2018) :=
    certificate P (BX04_table G).shortMean (k := 4036) (by norm_num) (by norm_num)
      (fun i => short_le _ _ (H.left i) (H.right i))
  refine h.lower (U := fun X => M X (fun _ => 1)) G.unitMass ?_
  filter_upwards [P] with X hX
  exact hX _ _ fun i => (mismatch_unit x y i).2

theorem BX05_minor (H : TraceLaws x y False) (G : GramAt M x y False)
    (P : PositiveMean M) :
    Minor atTop (fun X => M X (fun i => mismatch (x i) (y i))) bound := by
  refine certificate P (BX04_table G).sharpAverage (div_pos sharpMean_pos bound_pos)
    ?_ (fun i => sharp_le _ _ (H.left i) (H.right i))
  field_simp [sharpMean_pos.ne', bound_pos.ne'] <;> ring

theorem BX05 (H : TraceLaws x y False) (G : GramAt M x y False)
    (P : PositiveMean M) :
    bound ≤ liminf (fun X => M X (fun i => mismatch (x i) (y i))) atTop := by
  refine (BX05_minor H G P).lower (U := fun X => M X (fun _ => 1)) G.unitMass ?_
  filter_upwards [P] with X hX
  exact hX _ _ fun i => (mismatch_unit x y i).2

def disc (x y : ι → ℝ) (i : ι) : ℝ := mismatch (x i) (y i)
def lead (x y : ι → ℝ) (i : ι) : ℝ := greater (x i) (y i)

def Conclusion (l : Filter α) (s : Prop) (D A B : α → ℝ) : Prop :=
  bound ≤ liminf D l ∧
  (s → Tendsto D l (𝓝 (2/5)) ∧ Tendsto A l (𝓝 (1/5)) ∧ Tendsto B l (𝓝 (1/5)))

/-- Transfer is needed only for rows between zero and one. -/
structure Transfer (l : Filter α) (M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (N : (ι → ℝ) → α → ℝ) : Prop where
  lower : ∀ f, InUnit f → Minor atTop (fun X => M X f) bound → bound ≤ liminf (N f) l
  exactLimit : ∀ f, InUnit f → ∀ c, Moment M f c → Tendsto (N f) l (𝓝 c)

theorem compare {l : Filter α} [l.NeBot] {N : (ι → ℝ) → α → ℝ}
    (H : TraceLaws x y s) (G : GramAt M x y s) (P : PositiveMean M)
    (T : Transfer l M N) :
    Conclusion l s (N (disc x y)) (N (lead x y)) (N (lead y x)) := by
  by_cases hs : s
  · obtain ⟨hd,ha,hb⟩ := BX03 H G hs
    have d := T.exactLimit _ (mismatch_unit x y) _ hd
    exact ⟨gain.2.2.le.trans d.liminf_eq.symm.le, fun _ =>
      ⟨d, T.exactLimit _ (greater_unit x y) _ ha, T.exactLimit _ (greater_unit y x) _ hb⟩⟩
  · have e : s = False := propext (iff_false_intro hs)
    subst s
    exact ⟨T.lower _ (mismatch_unit x y) (BX05_minor H G P), fun hf => hf.elim⟩

end GL2Improvement
end
