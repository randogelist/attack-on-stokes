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

private theorem backward_prop_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) (T r : ℝ) :
    HasDerivAt (fun u => propagator A (T-u)) (-(propagator A (T-r) * A)) r := by
  have hp : HasDerivAt (propagator A) (propagator A (T-r) * A) (T-r) :=
    hasDerivAt_exp_smul_const A (T-r)
  have hs : HasDerivAt (fun u : ℝ => T-u) (-1) r := (hasDerivAt_id r).const_sub T
  have hc := HasDerivAt.scomp_of_eq (F := V →L[ℝ] V) (𝕜 := ℝ) (𝕜' := ℝ) r hp hs rfl
  rw [neg_one_smul] at hc
  exact hc

theorem terminal_deriv {z f : ℝ → M.X} {r T : ℝ} (hr : r ≤ T) (n : ℕ)
    (hd : Rate M ν z f r) : HasDerivAt (terminal M ν n T z)
      (B M n (M.S ν (T-r) (f r))) r := by
  let k := fun u => propagator (L M ν n) (T-u)
  have dk : HasDerivAt k (-(k r * L M ν n)) r :=
    backward_prop_deriv (L M ν n) T r
  unfold Rate at hd
  apply (dk.clm_apply ((B M n).hasFDerivAt.comp_hasDerivAt r hd)).congr_deriv
  change -(k r (L M ν n (B M n (twice M (z r))))) +
      k r (B M n ((-ν.val) • (z r - twice M (z r)) + f r)) = _
  rw [band_generator,map_add,map_add,neg_add_cancel_left]
  exact on_band M ν (sub_nonneg.mpr hr) n (f r)

/-- Keep the time shift and the integral on the same abstract space. -/
private theorem integrate_band {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (A : V →L[ℝ] V) (K : ℝ → V →L[ℝ] V)
    (hK : Continuous (fun p : ℝ × V => K p.1 p.2))
    {T : ℝ} {f v : ℝ → V} {x y : V}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (hd : ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt v (A (K (T-r) (f r))) r)
    (h₀ : v 0 = A x) (hT' : v T = A y) :
    A (x + ∫ r in (0 : ℝ)..T, K (T-r) (f r)) = A y := by
  let g (r : ℝ) := K (T-r) (f r)
  have hs : Continuous (fun r : ℝ => T-r) := continuous_const.sub continuous_id
  have hp : ContinuousOn (fun r => (T-r, f r)) (Icc 0 T) := hs.continuousOn.prodMk hf
  have hg : ContinuousOn g (Icc 0 T) := hK.comp_continuousOn hp
  have ha : ContinuousOn (fun r => A (g r)) (Icc 0 T) :=
    A.continuous.comp_continuousOn hg
  have he : (∫ r in (0 : ℝ)..T, A (g r)) = v T - v 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun r => A (g r))
      hT hv hd (ha.intervalIntegrable_of_Icc hT)
  change A (x + ∫ r in (0 : ℝ)..T, g r) = A y
  rw [map_add, ← A.intervalIntegral_comp_comm (hg.intervalIntegrable_of_Icc hT),
    he, h₀, hT', add_comm, sub_add_cancel]

private theorem terminal_start (M : Chart d Ω) (ν : MMSM.RealViscosity) (n : ℕ)
    (T : ℝ) (z : ℝ → M.X) (hT : 0 ≤ T) :
    terminal M ν n T z 0 = B M n (M.S ν T (twice M (z 0))) := by
  rw [terminal_at M ν n T z hT, sub_zero]

theorem variation {z f : ℝ → M.X} {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ r ∈ Ioo (0 : ℝ) T, Rate M ν z f r) :
    M.primitive ν (M.lower (z 0)) f T = twice M (z T) := by
  rw [Chart.primitive, show M.lower (M.lower (z 0)) = twice M (z 0) from rfl]
  apply band_ext (M := M)
  intro n
  exact integrate_band (V := M.X) (B M n) (M.S ν) (S_joint M ν)
    (T := T) (f := f) (v := terminal M ν n T z)
    (x := M.S ν T (twice M (z 0))) (y := twice M (z T)) hT hf
    (terminal_cont (M := M) (z := z) hc ν n)
    (fun r hr => terminal_deriv (M := M) (ν := ν) (T := T) (r := r)
      (z := z) (f := f) hr.2.le n (hd r hr))
    (terminal_start M ν n T z hT) (terminal_end M ν n T z)

end MMSMPhysical.LocalNative.Deterministic
end
