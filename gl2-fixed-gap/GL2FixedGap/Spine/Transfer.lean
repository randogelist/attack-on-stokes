import GL2FixedGap.Spine.Equal

/-! BX05. Transfer any constant in a prime-power minorant, with the
same denominator for the two choices of numerator. -/

set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement GL2Improvement.Native GL2PairingData Filter
open scoped Topology Classical

/-- Only the indicator is required to take values in [0,1]. -/
theorem BX05 {V : Type*} (R : Places V) {u v : V × ℕ → ℝ} {flag : Prop}
    (G : GramAt R.mean u v flag) (hp : R.PowerBound) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (k : Bool) {f : V × ℕ → ℝ} {c : ℝ}
    (hf : InUnit f)
    (hm : Minor atTop (fun X => intervalMean R.mean a b X f) c) :
    c ≤ liminf (R.proportion k a b f) atTop := by
  let W := intervalMean R.mean a b
  let err := fun X => R.proportion k a b f X - W X f
  have mass : Tendsto (fun X => W X (fun _ => 1)) atTop (𝓝 1) :=
    (G.interval ha hab).unitMass
  have he : Tendsto err atTop (𝓝 0) :=
    R.count_error ha hab (R.counts_of_tail G ha hab (hp.tail ha hab))
      (G.interval ha hab).unitMass k f hf
  obtain ⟨g,hg,hlo⟩ := hm
  have lower : Minor atTop (R.proportion k a b f) c := by
    refine ⟨fun X => err X + g X, by simpa only [zero_add] using he.add hg, ?_⟩
    filter_upwards [hlo] with X hX
    change g X ≤ W X f at hX
    calc
      err X + g X ≤ err X + W X f := add_le_add le_rfl hX
      _ = R.proportion k a b f X := sub_add_cancel _ _
  have upper : Tendsto (fun X => err X + W X (fun _ => 1)) atTop (𝓝 1) := by
    simpa only [zero_add] using he.add mass
  refine lower.lower upper ?_
  filter_upwards [R.interval_positive hab] with X hX
  have hle : W X f ≤ W X (fun _ => 1) := hX _ _ fun i => (hf i).2
  calc
    R.proportion k a b f X = err X + W X f := (sub_add_cancel _ _).symm
    _ ≤ err X + W X (fun _ => 1) := add_le_add le_rfl hle

open GL2Mismatch GrandRHGL12.Arithmetic
universe u
variable {K : Type u} [Field K] [NumberField K] (D : Pair K)
  {s : Prop} {a b t c : ℝ}

abbrev gapMean (a b : ℝ) := intervalMean (places D).mean a b

/-- These functions compare absolute values in the native unitary normalization.
The prime-power coordinate is unused here because Places.keep selects r = 1. -/
def totalCount (k : Bool) (a b t : ℝ) : ℝ → ℝ :=
  (places D).proportion k a b (fun i =>
    if t < |‖hecke D.left i.1.val‖ - ‖hecke D.right i.1.val‖| then 1 else 0)

def forwardCount (k : Bool) (a b t : ℝ) : ℝ → ℝ :=
  (places D).proportion k a b (fun i =>
    if t < ‖hecke D.left i.1.val‖ - ‖hecke D.right i.1.val‖ then 1 else 0)

def reverseCount (k : Bool) (a b t : ℝ) : ℝ → ℝ :=
  (places D).proportion k a b (fun i =>
    if t < ‖hecke D.right i.1.val‖ - ‖hecke D.left i.1.val‖ then 1 else 0)

private theorem first_power (k : Bool) (a b : ℝ) {f g : Row D.S → ℝ}
    (h : ∀ v : Good D.S, f (v, 0) = g (v, 0)) :
    (places D).proportion k a b f = (places D).proportion k a b g := by
  funext X
  unfold Places.proportion
  apply congrArg (fun z : ℝ => z / (places D).total a b X)
  unfold Places.count
  apply Finset.sum_congr rfl
  rintro ⟨v,n⟩ _
  by_cases he : (places D).keep k (v,n)
  · have hn : n = 0 := he.1
    rw [if_pos he, if_pos he, hn, h]
  · rw [if_neg he, if_neg he]

theorem totalCount_eq (k : Bool) (a b t : ℝ) :
    totalCount D k a b t =
      (places D).proportion k a b (fun i => totalHit t (x D i) (y D i)) := by
  unfold totalCount
  apply first_power D k a b
  intro v
  dsimp only [totalHit, x, y]
  rw [traceRow_one, traceRow_one, Real.sqrt_sq (norm_nonneg (hecke D.left v.val)),
    Real.sqrt_sq (norm_nonneg (hecke D.right v.val))]

theorem forwardCount_eq (k : Bool) (a b t : ℝ) :
    forwardCount D k a b t =
      (places D).proportion k a b (fun i => dirHit t (x D i) (y D i)) := by
  unfold forwardCount
  apply first_power D k a b
  intro v
  dsimp only [dirHit, x, y]
  rw [traceRow_one, traceRow_one, Real.sqrt_sq (norm_nonneg (hecke D.left v.val)),
    Real.sqrt_sq (norm_nonneg (hecke D.right v.val))]

theorem reverseCount_eq (k : Bool) (a b t : ℝ) :
    reverseCount D k a b t =
      (places D).proportion k a b (fun i => dirHit t (y D i) (x D i)) := by
  unfold reverseCount
  apply first_power D k a b
  intro v
  dsimp only [dirHit, x, y]
  rw [traceRow_one, traceRow_one, Real.sqrt_sq (norm_nonneg (hecke D.right v.val)),
    Real.sqrt_sq (norm_nonneg (hecke D.left v.val))]

theorem total_lower (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool)
    (hm : Minor atTop (fun X => gapMean D a b X (fun i => totalHit t (x D i) (y D i))) c) :
    c ≤ liminf (totalCount D k a b t) atTop := by
  obtain ⟨A⟩ := h
  rw [totalCount_eq]
  exact GL2FixedGap.BX05 (places D) A.gram (powerBound D) ha hab k
    (total_unit t (x D) (y D)) hm

theorem forward_lower (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool)
    (hm : Minor atTop (fun X => gapMean D a b X (fun i => dirHit t (x D i) (y D i))) c) :
    c ≤ liminf (forwardCount D k a b t) atTop := by
  obtain ⟨A⟩ := h
  rw [forwardCount_eq]
  exact GL2FixedGap.BX05 (places D) A.gram (powerBound D) ha hab k
    (dir_unit t (x D) (y D)) hm

theorem reverse_lower (h : NativePD D s) (ha : 0 ≤ a) (hab : a < b) (k : Bool)
    (hm : Minor atTop (fun X => gapMean D a b X (fun i => dirHit t (y D i) (x D i))) c) :
    c ≤ liminf (reverseCount D k a b t) atTop := by
  obtain ⟨A⟩ := h
  rw [reverseCount_eq]
  exact GL2FixedGap.BX05 (places D) A.gram (powerBound D) ha hab k
    (dir_unit t (y D) (x D)) hm

theorem equal_profile (h : NativePD D s) (hs : s) (ha : 0 ≤ a) (hab : a < b)
    (k : Bool) (ht : 0 ≤ t) :
    Tendsto (totalCount D k a b t) atTop (𝓝 (if t < 1 then 2/5 else 0)) ∧
    Tendsto (forwardCount D k a b t) atTop (𝓝 (if t < 1 then 1/5 else 0)) ∧
    Tendsto (reverseCount D k a b t) atTop (𝓝 (if t < 1 then 1/5 else 0)) := by
  obtain ⟨A⟩ := h
  have G := A.gram.interval ha hab
  obtain ⟨hd,hf,hr⟩ := BX01_equal (traceLaws D A) G hs ht
  have I := (places D).counts_of_tail A.gram ha hab ((powerBound D).tail ha hab)
  have T : Transfer atTop (gapMean D a b) ((places D).proportion k a b) :=
    transport_id ((places D).interval_positive hab) G.unitMass
      ((places D).count_error ha hab I G.unitMass k)
  rw [totalCount_eq, forwardCount_eq, reverseCount_eq]
  exact ⟨T.exactLimit _ (total_unit t (x D) (y D)) _ hd,
    T.exactLimit _ (dir_unit t (x D) (y D)) _ hf,
    T.exactLimit _ (dir_unit t (y D) (x D)) _ hr⟩

theorem equal_limits (h : NativePD D s) (hs : s) (ha : 0 ≤ a) (hab : a < b)
    (k : Bool) (ht : 0 ≤ t) (ht1 : t < 1) :
    Tendsto (totalCount D k a b t) atTop (𝓝 (2/5)) ∧
    Tendsto (forwardCount D k a b t) atTop (𝓝 (1/5)) ∧
    Tendsto (reverseCount D k a b t) atTop (𝓝 (1/5)) := by
  simpa only [if_pos ht1] using equal_profile D h hs ha hab k ht

theorem large_equal_limits (h : NativePD D s) (hs : s) (ha : 0 ≤ a) (hab : a < b)
    (k : Bool) (ht1 : 1 ≤ t) :
    Tendsto (totalCount D k a b t) atTop (𝓝 0) ∧
    Tendsto (forwardCount D k a b t) atTop (𝓝 0) ∧
    Tendsto (reverseCount D k a b t) atTop (𝓝 0) := by
  simpa only [if_neg (not_lt.mpr ht1)] using
    equal_profile D h hs ha hab k (zero_le_one.trans ht1)

end GL2FixedGap
end
