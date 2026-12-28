import TheEndOfRH.GL2PairingData.Spine.Signs
import TheEndOfRH.GL2AdjointMismatchImprovement.Native

/-!
Count first powers inside a prescribed sign class. Both proportions use
the same ambient denominator, including the omitted places. The ratio
normalizes by all retained first powers in the class, even when the
numerator selects only degree-one places.
-/
set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement Filter
open scoped Topology

variable {V : Type*} {d : ℕ} (R : Places V) (S : Signs V d) (p : Pattern d) (k : Bool)
  {x y : V × ℕ → ℝ} {s : Prop} {a b : ℝ}

def relative (a b : ℝ) (f : V × ℕ → ℝ) (X : ℝ) : ℝ :=
  R.proportion k a b (fun i => S.mask p i * f i) X / R.proportion false a b (S.mask p) X

private theorem interval_mask (a b X : ℝ) (f : V × ℕ → ℝ) :
    intervalMean (S.restrictMean p R.mean) a b X f =
      (2 : ℝ)^d * intervalMean R.mean a b X (fun i => S.mask p i * f i) := by
  have hr (t : ℝ) : S.restrictMean p R.mean t f =
      (2 : ℝ)^d * R.mean t (fun i => S.mask p i * f i) := rfl
  simp only [intervalMean, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hr]
  ring

theorem interval_mask_positive (hab : a < b) :
    PositiveMean (intervalMean (S.restrictMean p R.mean) a b) := by
  filter_upwards [R.interval_positive hab] with X hX
  intro f g h
  rw [interval_mask R S p, interval_mask R S p]
  exact mul_le_mul_of_nonneg_left
    (hX _ _ fun i => mul_le_mul_of_nonneg_left (h i) (S.mask_unit p i).1) (by positivity)

private theorem scaled_error (G : GramAt R.mean x y s) (hR : R.PowerBound)
    (ha : 0 ≤ a) (hab : a < b) {f : V × ℕ → ℝ} (hf : InUnit f) :
    Tendsto (fun X => (2 : ℝ)^d * R.proportion k a b (fun i => S.mask p i * f i) X -
      intervalMean (S.restrictMean p R.mean) a b X f) atTop (𝓝 0) := by
  have hu : InUnit (fun i => S.mask p i * f i) := by
    intro i
    obtain ⟨hl,hu⟩ := S.mask_unit p i
    exact ⟨mul_nonneg hl (hf i).1, (mul_le_of_le_one_right hl (hf i).2).trans hu⟩
  have he := R.count_error ha hab (R.counts_of_tail G ha hab (hR.tail ha hab))
    (G.interval ha hab).unitMass k _ hu
  simpa only [interval_mask R S p, mul_sub, mul_zero] using he.const_mul ((2 : ℝ)^d)

/-- In particular, every such class has positive mass for all sufficiently large X. -/
theorem classDenominator (G : GramAt R.mean x y s) (H : GramAt (S.restrictMean p R.mean) x y s)
    (hR : R.PowerBound) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun X => (2 : ℝ)^d * R.proportion false a b (S.mask p) X) atTop (𝓝 1) := by
  have h1 : InUnit (fun _ : V × ℕ => (1 : ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩
  have he := scaled_error R S p false G hR ha hab h1
  have hm : Tendsto (fun X => intervalMean (S.restrictMean p R.mean) a b X (fun _ => 1))
      atTop (𝓝 1) := (H.interval ha hab).unitMass
  simpa only [mul_one, sub_add_cancel, zero_add] using he.add hm

/-- Tendsto.div returns the quotient of functions. Expose its value
at each cutoff before simplifying the numerator and the limit. -/
private theorem div_limit {N D : ℝ → ℝ} {c : ℝ}
    (hn : Tendsto N atTop (𝓝 c)) (hd : Tendsto D atTop (𝓝 1)) :
    Tendsto (fun X => N X / D X) atTop (𝓝 c) := by
  have h := hn.div hd one_ne_zero
  rw [div_one] at h
  exact h.congr' (Eventually.of_forall fun _ => rfl)

private theorem ratio_lower {N D A U : ℝ → ℝ} {c : ℝ}
    (he : Tendsto (fun X => N X - A X) atTop (𝓝 0))
    (hd : Tendsto D atTop (𝓝 1)) (hu : Tendsto U atTop (𝓝 1))
    (hau : ∀ᶠ X in atTop, A X ≤ U X) (hm : Minor atTop A c) :
    c ≤ liminf (fun X => N X / D X) atTop := by
  have hp := (tendsto_order.1 hd).1 0 zero_lt_one
  have move (g : ℝ → ℝ) (t : ℝ) (hg : Tendsto g atTop (𝓝 t)) :
      Tendsto (fun X => (N X - A X + g X) / D X) atTop (𝓝 t) := by
    simpa only [zero_add] using div_limit (he.add hg) hd
  obtain ⟨g,hg,hga⟩ := hm
  have hlow : Minor atTop (fun X => N X / D X) c := by
    refine ⟨_,move g c hg,?_⟩
    filter_upwards [hp, hga] with X hx hX
    exact div_le_div_of_nonneg_right (by linarith only [hX]) hx.le
  refine hlow.lower (move U 1 hu) ?_
  filter_upwards [hp, hau] with X hx hX
  exact div_le_div_of_nonneg_right (by linarith only [hX]) hx.le

private theorem relative_scaled (a b : ℝ) (f : V × ℕ → ℝ) :
    relative R S p k a b f = fun X =>
      ((2 : ℝ)^d * R.proportion k a b (fun i => S.mask p i * f i) X) /
      ((2 : ℝ)^d * R.proportion false a b (S.mask p) X) := by
  funext X
  exact (mul_div_mul_left _ _ (by positivity : (2 : ℝ)^d ≠ 0)).symm

theorem classLower (G : GramAt R.mean x y s) (H : GramAt (S.restrictMean p R.mean) x y s)
    (hR : R.PowerBound) (ha : 0 ≤ a) (hab : a < b) {c : ℝ} {f : V × ℕ → ℝ}
    (hf : InUnit f) (hm : Minor atTop (fun X => intervalMean (S.restrictMean p R.mean) a b X f) c) :
    c ≤ liminf (relative R S p k a b f) atTop := by
  rw [relative_scaled]
  let M := intervalMean (S.restrictMean p R.mean) a b
  refine ratio_lower (A := fun X => M X f) (U := fun X => M X (fun _ => 1))
    (scaled_error R S p k G hR ha hab hf) (classDenominator R S p G H hR ha hab)
    (H.interval ha hab).unitMass ?_ hm
  filter_upwards [interval_mask_positive R S p hab] with X hX
  exact hX _ _ fun i => (hf i).2

theorem classTransfer (G : GramAt R.mean x y s) (H : GramAt (S.restrictMean p R.mean) x y s)
    (hR : R.PowerBound) (ha : 0 ≤ a) (hab : a < b) :
    Transfer atTop (intervalMean (S.restrictMean p R.mean) a b) (relative R S p k a b) := by
  constructor
  · intro f hf hm
    exact classLower R S p k G H hR ha hab hf hm
  · intro f hf c hm
    rw [relative_scaled]
    unfold Moment at hm
    have he := scaled_error R S p k G hR ha hab hf
    have hd := classDenominator R S p G H hR ha hab
    simpa only [sub_add_cancel, zero_add] using div_limit (he.add hm) hd

end GL2PairingData
end
