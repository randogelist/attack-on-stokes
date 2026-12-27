import MMSMPhysical.LocalNative.Deterministic.Spine.Order
import MMSMPhysical.LocalNative.Deterministic.Spine.LinearBand

/-! The finite-band terminal propagator is differentiable in operator norm.
No operator-norm continuity of the full heat semigroup at zero is used. -/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}
open Band

def Rate (M : Chart d Ω) (ν : MMSM.RealViscosity) (z : ℝ → M.X) (f : ℝ → M.X)
    (r : ℝ) : Prop :=
  HasDerivAt (fun u => twice M (z u)) ((-ν.val) • (z r - twice M (z r)) + f r) r

theorem band_ext {x y : M.X} (h : ∀ n, B M n x = B M n y) : x = y := by
  have he : (fun n => E M n x) = fun n => E M n y := by
    funext n
    rw [← JB, ← JB M n y, h]
  exact tendsto_nhds_unique (strong M x) (he.symm ▸ strong M y)

def terminal (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ) (T : ℝ)
    (z : ℝ → M.X) (r : ℝ) :=
  propagator (L M ν n) (T-r) (B M n (twice M (z r)))

theorem terminal_at (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ) (T : ℝ)
    (z : ℝ → M.X) {r : ℝ} (hr : r ≤ T) :
    terminal M ν n T z r = B M n (M.S ν (T-r) (twice M (z r))) :=
  on_band M ν (sub_nonneg.mpr hr) n _

theorem terminal_end (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ) (T : ℝ)
    (z : ℝ → M.X) : terminal M ν n T z T = B M n (twice M (z T)) := by
  rw [terminal_at M ν n T z le_rfl,sub_self,M.S_zero]

theorem terminal_cont {s T : ℝ} {z : ℝ → M.X} (hc : ContinuousOn z (Icc s T))
    (ν : MMSM.RealViscosity) (n : ℕ) : ContinuousOn (terminal M ν n T z) (Icc s T) := by
  have cp : Continuous (propagator (L M ν n)) :=
    (show Differentiable ℝ (propagator (L M ν n)) from fun t =>
      (hasDerivAt_exp_smul_const (L M ν n) t).differentiableAt).continuous
  exact (cp.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
    ((B M n).continuous.comp_continuousOn ((twice M).continuous.comp_continuousOn hc))

theorem band_generator (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ) (x : M.X) :
    L M ν n (B M n (twice M x)) = B M n ((-ν.val) • (x - twice M x)) := by
  have h : B M n (B M n (B M n (twice M x))) = B M n x := by
    change B M n (B M n (B M n (M.lower (M.lower x)))) = _
    rw [BJ, commute M (weight M n) (cut M n), BJ,
      commute M (weight M n) (cut M n), commute M (weight M n) (cut M n),
      nested M le_rfl, nested M le_rfl]
  change (-ν.val) • (B M n (B M n (B M n (twice M x))) - B M n (twice M x)) = _
  rw [h,map_smul,map_sub]

theorem terminal_deriv {z f : ℝ → M.X} {r T : ℝ} (hr : r ≤ T) (n : ℕ)
    (hd : Rate M ν z f r) : HasDerivAt (terminal M ν n T z)
      (B M n (M.S ν (T-r) (f r))) r := by
  let k := fun u => propagator (L M ν n) (T-u)
  have dk : HasDerivAt k (-(k r * L M ν n)) r := by
    have hh := (hasDerivAt_exp_smul_const (L M ν n) (T-r)).scomp r
      ((hasDerivAt_const r T).sub (hasDerivAt_id r))
    simpa [k,propagator,Function.comp_def] using hh
  unfold Rate at hd
  apply (dk.clm_apply ((B M n).hasFDerivAt.comp_hasDerivAt r hd)).congr_deriv
  change -(k r (L M ν n (B M n (twice M (z r))))) +
      k r (B M n ((-ν.val) • (z r - twice M (z r)) + f r)) = _
  rw [band_generator,map_add,map_add,neg_add_cancel_left]
  exact on_band M ν (sub_nonneg.mpr hr) n _

theorem variation {z f : ℝ → M.X} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ r ∈ Ioo (0 : ℝ) T, Rate M ν z f r) :
    M.primitive ν (M.lower (z 0)) f T = twice M (z T) := by
  have hi : IntervalIntegrable (fun r => M.S ν (T-r) (f r)) volume 0 T :=
    ((S_joint M ν).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk hf)).intervalIntegrable_of_Icc hT
  apply band_ext
  intro n
  have hbi := (B M n).intervalIntegral_comp_comm hi
  have hci : ContinuousOn (fun r => B M n (M.S ν (T-r) (f r))) (Icc 0 T) :=
    (B M n).continuous.comp_continuousOn ((S_joint M ν).comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.prodMk hf))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT (terminal_cont hc ν n)
    (fun r hr => terminal_deriv hr.2.le n (hd r hr)) (hci.intervalIntegrable_of_Icc hT)
  rw [terminal_end, terminal_at M ν n T z hT,sub_zero] at he
  unfold Chart.primitive
  rw [map_add, ← hbi,he]
  change B M n (M.S ν T (twice M (z 0))) + _ = _
  abel

end MMSMPhysical.LocalNative.Deterministic
end
