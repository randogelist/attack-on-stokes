import TheEndOfRH.GL2PairingData.Spine.Model
import TheEndOfRH.GL2PairingData.Spine.Marginal

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

variable {V : Type*} {A : Type*} {B : Type*} {d : ℕ} {R : Places V} {S : Signs V d}
  {x y t : V × ℕ → ℝ} {s : Prop} {L : Lifts A B}

theorem no_j_of_small {u : ℝ} (h : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 4) : ¬ InJ u := by
  intro hj
  obtain ⟨h0,h1,h2,h4⟩ := inJ_excludes hj
  exact h.elim h0 (fun e => e.elim h1 (fun e' => e'.elim h2 h4))

theorem vanish_counts {f : V × ℕ → ℝ} (h : ∀ v, (R.q v).Prime → f (v,0) = 0)
    (a b X : ℝ) : R.proportion true a b f X = 0 := by
  unfold Places.proportion Places.count
  rw [Finset.sum_eq_zero, zero_div]
  rintro ⟨v,n⟩ _
  by_cases hk : R.keep true (v,n)
  · rw [if_pos hk]
    have hn : n = 0 := hk.1
    have hp : (R.q v).Prime := hk.2 rfl
    subst n
    exact h v hp
  · rw [if_neg hk]

/-- Passing to the bounded indicator is essential here. -/
theorem marginal_prime (G : GramAt R.mean x y s) (pb : R.PowerBound)
    (m : Marginal (intervalMean R.mean 0 1) t) (hn : ∀ i, 0 ≤ t i) :
    ∃ v, (R.q v).Prime ∧ InJ (t (v,0)) := by
  by_contra h
  have vanish (v : V) (hp : (R.q v).Prime) : hit (t (v,0)) = 0 :=
    if_neg (fun hj => h ⟨v,hp,hj⟩)
  let M := intervalMean R.mean 0 1
  have h₀ : (0:ℝ) ≤ 0 := le_rfl
  have h₁ : (0:ℝ) < 1 := zero_lt_one
  have err := R.count_error h₀ h₁ (R.counts_of_tail G h₀ h₁ (pb.tail h₀ h₁))
    (G.interval h₀ h₁).unitMass true _ (hit_unit t)
  have he : Tendsto (fun X => M X (fun i => hit (t i))) atTop (𝓝 0) := by
    have hz (X : ℝ) : R.proportion true 0 1 (fun i => hit (t i)) X = 0 :=
      vanish_counts (f := fun i => hit (t i)) vanish 0 1 X
    simpa only [M,hz,zero_sub,neg_neg,neg_zero] using err.neg
  have hlt : (1:ℝ)/6 ≤ 0 := by
    have hlim : Tendsto (fun X => M X (fun i => selector (t i))) atTop (𝓝 (1/6)) :=
      m.selector_mean
    apply le_of_tendsto_of_tendsto hlim he
    filter_upwards [R.interval_positive h₁] with X hp
    exact hp _ _ fun i => selector_le_hit _ (hn i)
  norm_num at hlt

theorem not_exceptional (G : GramAt R.mean x y s) (pb : R.PowerBound)
    (E : EulerInputs R S x y L) (hn : ∀ i, 0 ≤ t i)
    (m : Marginal R.mean t) (mi : Marginal (intervalMean R.mean 0 1) t) :
    ¬ Exceptional S t := by
  rintro (⟨c,hc,hz⟩ | hsmall)
  · exact m.no_dihedral R.positive (E.quadratic_zero c hc) (S.twist_sign c) hz
  · obtain ⟨v,_,hj⟩ := marginal_prime G pb mi hn
    exact no_j_of_small (hsmall v) hj

theorem eligible_of_gram (F : Comparison S x y L) (E : EulerInputs R S x y L)
    (pb : R.PowerBound) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (G : GramAt R.mean x y s) : L.Eligible := by
  have H := G.interval (α := 0) (β := 1) le_rfl zero_lt_one
  refine ⟨?_,?_,?_⟩
  · by_contra h
    exact not_exceptional G pb E nx (marginal_left G) (marginal_left H) (F.left h)
  · by_contra h
    exact not_exceptional G pb E ny (marginal_right G) (marginal_right H) (F.right h)
  · intro eq
    have z : (fun i => (x i - y i)^2) = 0 := by funext i; simp [F.adjoint eq]
    have h := G.square
    unfold Moment at h
    rw [z] at h
    simp only [map_zero] at h
    have hbad : (2:ℝ) = 0 := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at hbad

theorem BX06 (F : Comparison S x y L) (E : EulerInputs R S x y L)
    (pb : R.PowerBound) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) :
    (PD R x y s ↔ L.Eligible ∧ (s ↔ L.Same)) ∧
    (GramAt R.mean x y s ↔ PD R x y s) := by
  have go : GramAt R.mean x y s → L.Eligible ∧ (s ↔ L.Same) := by
    intro G
    have he := eligible_of_gram F E pb nx ny G
    exact ⟨he,flag_unique G (construct F E he Iff.rfl).gram⟩
  have back : L.Eligible ∧ (s ↔ L.Same) → PD R x y s :=
    fun h => construct F E h.1 h.2
  exact ⟨⟨fun h => go h.gram,back⟩,⟨fun h => back (go h),fun h => h.gram⟩⟩

end GL2PairingData
end
