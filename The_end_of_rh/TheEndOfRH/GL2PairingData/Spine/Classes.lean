import TheEndOfRH.GL2PairingData.Spine.Converse
import TheEndOfRH.GL2PairingData.Spine.ClassCounts
import TheEndOfRH.GL2PairingData.Spine.Spanning

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

variable {V : Type*} {A : Type*} {B : Type*} {d : ℕ} {R : Places V} {S : Signs V d}
  {x y t : V × ℕ → ℝ} {s : Prop} {L : Lifts A B}

/-- Both prime-density estimates use the same normalized class average. -/
theorem class_j (p : Pattern d) (G : GramAt R.mean x y s)
    (H : GramAt (S.restrictMean p R.mean) x y s)
    (pb : R.PowerBound) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (m : Marginal (intervalMean (S.restrictMean p R.mean) a b) t)
    (hn : ∀ i, 0 ≤ t i) :
    (1:ℝ)/6 ≤ liminf (relative R S p true a b (fun i => hit (t i))) atTop := by
  apply classLower R S p true G H pb ha hab (hit_unit t)
  refine ⟨_,m.selector_mean,?_⟩
  filter_upwards [interval_mask_positive R S p hab] with X hX
  exact hX _ _ fun i => selector_le_hit _ (hn i)

theorem BX09 (E : EulerInputs R S x y L) (he : L.Eligible)
    (pb : R.PowerBound) (G : GramAt R.mean x y s) (T : TraceLaws x y s)
    (p : Pattern d) (k : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Conclusion atTop s (relative R S p k a b (disc x y))
      (relative R S p k a b (lead x y)) (relative R S p k a b (lead y x)) := by
  have H := BX07 E he G p
  exact GL2Improvement.compare T (H.interval ha hab) (interval_mask_positive R S p hab)
    (classTransfer R S p k G H pb ha hab)

/-- A positive lower limit forces a degree-one witness with the chosen signs. -/
theorem extract_prime (p : Pattern d) {f : V × ℕ → ℝ} {a b c : ℝ} (hc : 0 < c)
    (h : c ≤ liminf (relative R S p true a b f) atTop) :
    ∃ v, (R.q v).Prime ∧ f (v,0) ≠ 0 ∧ S.atPrime v = p := by
  by_contra hn
  have hv (v : V) (hp : (R.q v).Prime) : S.mask p (v,0) * f (v,0) = 0 := by
    by_cases e : S.atPrime v = p
    · have h0 : f (v,0) = 0 := by
        by_contra hne
        exact hn ⟨v,hp,hne,e⟩
      rw [h0,mul_zero]
    · rw [Signs.mask, if_neg (mt (S.matches_first p v).mp e),zero_mul]
  have z : Tendsto (relative R S p true a b f) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun X => by
      unfold relative
      rw [vanish_counts (R := R) (f := fun i => S.mask p i * f i) hv, zero_div]
  rw [z.liminf_eq] at h
  exact hc.not_ge h

theorem finite_side (G : GramAt R.mean x y s)
    (H : ∀ p : Pattern d, GramAt (S.restrictMean p R.mean) x y s)
    (pb : R.PowerBound) (hn : ∀ i, 0 ≤ t i)
    (hm : ∀ p, Marginal (intervalMean (S.restrictMean p R.mean) 0 1) t) :
    Witness R S t := by
  apply spanning
  intro p
  have h := class_j p G (H p) pb le_rfl zero_lt_one (hm p) hn
  obtain ⟨v,hp,hv,he⟩ := extract_prime p (by norm_num : (0:ℝ) < 1/6) h
  refine ⟨v,hp,?_,he⟩
  by_contra hbad
  apply hv
  exact if_neg hbad

end GL2PairingData
end
