import Spine.Bridges.GraphData
import Spine.Bridges.TimeLocal
import Spine.Bridges.TimeCausality
import Mathlib.MeasureTheory.Function.Holder

namespace AttackOnStokes.Bridges.RetardedResponse
open MeasureTheory Set FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
  rw [ENNReal.toReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private def insert {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V →L[ℝ] WithLp 2 (E × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E V).symm.toContinuousLinearMap.comp
    ((0 : V →L[ℝ] E).prod (ContinuousLinearMap.id ℝ V))

private theorem norm_insert {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : V) : ‖insert (E:=E) f‖ = ‖f‖ := by
  have H := WithLp.prod_norm_sq_eq_of_L2 (insert (E:=E) f)
  change ‖insert (E:=E) f‖^2 = ‖(0:E)‖^2+‖f‖^2 at H
  simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add] at H
  nlinarith only [H,norm_nonneg (insert (E:=E) f),norm_nonneg f]

/-- Operator norm of a spatial real bilinear forcing map. -/
def spatialNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E) := ‖B‖

theorem spatial_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E) :
    0 ≤ spatialNorm B := norm_nonneg B

private theorem spatial_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] E) (x y : E) :
    ‖B x y‖ ≤ spatialNorm B * ‖x‖ * ‖y‖ := B.le_opNorm₂ x y

private theorem holder_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : E →L[ℝ] E →L[ℝ] E) (x y : Lp E 4 μ) : ‖B.holder 2 x y‖ ≤ spatialNorm B * ‖x‖ * ‖y‖ :=
  B.norm_holder_apply_apply_le (r:=2) x y

variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable {b : Bool} {T ν c : ℝ} {hT : 0 < T} {hν : 0 < ν}
variable (Q : Bounded M b hT hν c) (hc : 0 ≤ c) (B : H M →L[ℝ] H M →L[ℝ] H M)

include Q hc B in
private def pair (u : Data M T) : Data M T →L[ℝ] F M T :=
  let E := embedding M Q hc
  let L := B.holderL (volume.restrict (Icc 0 T)) 4 4 2
  (L (E u)).comp E

/-- Zero initial trace and signed, normalized physical forcing in actual
Stokes coordinates. The native inverse recovers the retarded solution. -/
def response (a : ℝ) (u : Data M T) : Data M T →L[ℝ] Data M T :=
  (insert (E:=H M) (V:=F M T)).comp (a • pair M Q hc B u)

theorem initial (a : ℝ) (u v : Data M T) : (response M Q hc B a u v).fst=0 := rfl

theorem forcing (a : ℝ) (u v : Data M T) :
    ((response M Q hc B a u v).snd : ℝ → H M) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => a • B (mid M (b:=b) (hT:=hT) (hν:=hν) u t) (mid M (b:=b) (hT:=hT) (hν:=hν) v t) := by
  let E := embedding M Q hc
  let f := B.holder 2 (E u) (E v)
  change ((a • f : F M T) : ℝ → H M) =ᵐ[_] _
  filter_upwards [Lp.coeFn_smul a f,B.coeFn_holder (r:=2) (E u) (E v),embedding_ae M Q hc u,embedding_ae M Q hc v] with t hs hp hu hv
  exact hs.trans (congrArg (fun z : H M => a • z) (hp.trans (congrArg₂ (fun x y : H M => B x y) hu hv)))

theorem global (a : ℝ) (u v : Data M T) :
    ‖response M Q hc B a u v‖ ≤ (‖a‖*spatialNorm B*c^2)*‖u‖*‖v‖ := by
  let E := embedding M Q hc
  let f := B.holder 2 (E u) (E v)
  change ‖insert (E:=H M) (a • f)‖ ≤ _
  rw [norm_insert,norm_smul]
  have eg := embedding_bound M Q hc
  have hf := holder_bound B (E u) (E v)
  have he := mul_le_mul (mul_le_mul_of_nonneg_left (eg u) (spatial_nonneg B)) (eg v)
    (norm_nonneg (E v)) (mul_nonneg (spatial_nonneg B) (mul_nonneg hc (norm_nonneg u)))
  exact (mul_le_mul_of_nonneg_left (hf.trans he) (norm_nonneg a)).trans_eq (by ring)

include Q in
theorem moment (u : Data M T) :
    IntegrableOn (fun t => ‖mid M (b:=b) (hT:=hT) (hν:=hν) u t‖^4) (Icc 0 T) ∧
      (∫ t in Icc 0 T, ‖mid M (b:=b) (hT:=hT) (hν:=hν) u t‖^4) ≤ c^4*‖u‖^4 := by
  have H := Q (solve M b hT hν u)
  have e := congrArg (fun z : ℝ => c^4*z^2) (weighted M b hT hν u)
  exact ⟨H.1,H.2.trans_eq (e.trans (by ring))⟩

private theorem past (a : ℝ) (u : Data M T) {m : ℕ} (q : TimePartition.Mesh T m) (i : ℕ) (v : Data M T) :
    let K := response M Q hc B a u
    TimeCuts.prefixCut q i (K v)=TimeCuts.prefixCut q i (K (TimeCuts.prefixCut q i v)) :=
  TimeCausality.prefix_response M b hT hν (response M Q hc B a u)
    (fun t z => a • B (mid M (b:=b) (hT:=hT) (hν:=hν) u t) (SpectralInterpolation.middle M z))
    (initial M Q hc B a u) (forcing M Q hc B a u) q i v

/-- Every fixed physical graph ball admits the registered finite causal
inverse, once the bounded spatial projected convolution has been supplied. -/
theorem inverse_le {R κ D : ℝ} (a : ℝ) (hB : spatialNorm B ≤ D) (hk : (‖a‖*D)*c^2 = 2*κ) (hR : 0 ≤ R) (u : Data M T) (hu : ‖u‖≤R) :
    let K := response M Q hc B a u
    ∃ V : Data M T →L[ℝ] Data M T, (∀ x, V x - K (V x)=x) ∧ (∀ x, V (x-K x)=x) ∧
      ‖V‖ ≤ 2*∑ j ∈ Finset.range (TimePartition.cells κ R+1), (1+4*κ*R)^j := by
  let K := response M Q hc B a u
  let size (x : Data M T) (t : ℝ) := ‖mid M (b:=b) (hT:=hT) (hν:=hν) x t‖
  have hs := mul_le_mul_of_nonneg_left hB (norm_nonneg a)
  have hD := mul_nonneg (norm_nonneg a) ((spatial_nonneg B).trans hB)
  apply TimeLocal.inverse hT hD hc hk hR u hu size (fun x => GraphInterpolation.middleSize_measurable M (solve M b hT hν x))
    (moment M Q) K (initial M Q hc B a u) _ _ (past M Q hc B a u)
  · intro x
    filter_upwards [forcing M Q hc B a u x] with t h
    rw [h,norm_smul]
    have G := mul_le_mul_of_nonneg_left (spatial_bound B (mid M (b:=b) (hT:=hT) (hν:=hν) u t) (mid M (b:=b) (hT:=hT) (hν:=hν) x t)) (norm_nonneg a)
    refine G.trans ?_
    change ‖a‖*(spatialNorm B*size u t*size x t) ≤ _
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (norm_nonneg _)
  · apply K.opNorm_le_bound
    · rw [← hk]; positivity
    · intro x
      exact (global M Q hc B a u x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right hs (sq_nonneg c)) hu (norm_nonneg u) (mul_nonneg hD (sq_nonneg c))) (norm_nonneg x) |>.trans_eq (by rw [hk]))

theorem inverse {R κ : ℝ} (a : ℝ) (hk : (‖a‖*spatialNorm B)*c^2 = 2*κ) (hR : 0 ≤ R) (u : Data M T) (hu : ‖u‖≤R) :
    let K := response M Q hc B a u
    ∃ V : Data M T →L[ℝ] Data M T, (∀ x, V x - K (V x)=x) ∧ (∀ x, V (x-K x)=x) ∧
      ‖V‖ ≤ 2*∑ j ∈ Finset.range (TimePartition.cells κ R+1), (1+4*κ*R)^j := inverse_le M Q hc B a le_rfl hk hR u hu

#print axioms response
#print axioms forcing
#print axioms inverse
end
end AttackOnStokes.Bridges.RetardedResponse
