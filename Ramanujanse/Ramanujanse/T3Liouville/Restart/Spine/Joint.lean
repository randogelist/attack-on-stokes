import Ramanujanse.T3Liouville.Restart.Spine.Window
import Ramanujanse.T3Liouville.Restart.Spine.Tail

/-! R09. Obtain a genuine limit of the real total payments on the product
filter of cutoffs and strong H¹ restart data. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.EhrenfestObstruction MethbokeAddon.WeakFouriermanB
open AttackOnStokes.XRegular
open scoped Topology Interval

namespace T3Liouville.R89

set_option maxHeartbeats 1500000

/-- The center is one fixed smooth datum. No bound on the unprojected
high frequencies of the perturbation is needed. -/
theorem moving_action {ι : Type} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ν : ℝ} {hν : 0 < ν} (hnse : NSE_B ν) (a : SmoothDatum)
    (n : ι → ℕ) (b : ι → SmoothDatum) (hn : Tendsto n l atTop)
    (hnear : Tendsto (fun i => coefficientDissipation (n i+1)
      (state ν hν (b i) (n i) 0 - state ν hν a (n i) 0)) l (𝓝 0)) :
    ∃ L : ℝ, Tendsto (fun i => totalAction ν hν (b i) (n i)) l (𝓝 L) := by
  refine limit_of_windows (fun i => totalAction ν hν (b i) (n i))
    (fun T i => paid ν hν (b i) (n i) T)
    (window_limit (hν := hν) hnse a n b hn hnear) ?_
  intro ε hε
  obtain ⟨R, _, hR⟩ := initial_ball ν hν a
  obtain ⟨T, hT, htail⟩ := uniform_tail ν hν (2 + 2 * R^2) (by positivity) ε hε
  refine ⟨T, hT, ?_⟩
  filter_upwards [hnear.eventually (Iio_mem_nhds zero_lt_one)] with i hi
  apply htail (n i) (b i)
  have he : coefficientDissipation (n i+1)
      (state ν hν (b i) (n i) 0 - state ν hν a (n i) 0) ≤ 1 := le_of_lt hi
  have he' : 2 * coefficientDissipation (n i+1)
      (state ν hν (b i) (n i) 0 - state ν hν a (n i) 0) ≤ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he zero_le_two
  exact (coefficientDissipation_le_error_plus_reference (n i+1)
    (state ν hν (b i) (n i) 0) (state ν hν a (n i) 0)).trans
      (add_le_add he'
        (mul_le_mul_of_nonneg_left (hR (n i)) zero_le_two))

private theorem initial_distance (ν : ℝ) (hν : 0 < ν) (a b : SmoothDatum)
    (n : ℕ) (z y : H1) (ha : datumFourierCoeff a.val = z.val)
    (hb : datumFourierCoeff b.val = y.val) :
    coefficientDissipation (n+1) (state ν hν b n 0 - state ν hν a n 0) ≤ dist y z ^ 2 := by
  let c := state ν hν b n 0 - state ν hν a n 0
  have hzero : ∀ i : Fin 3, (y - z).val 0 i = 0 := by
    intro i
    change y.val 0 i - z.val 0 i = 0
    rw [← hb, ← ha, smoothSigmaZero_fourier_meanZero b.property i,
      smoothSigmaZero_fourier_meanZero a.property i, sub_zero]
  have hid : finiteSobolev 1 (n+1) c = torusSobolevCutoff 1 (n+1) (y - z) := by
    apply Subtype.ext
    rw [finiteSobolev_coeff, torusSobolevCutoff_eq_galerkinCutoff 1 (n+1) (y - z) hzero]
    change cutoffCoeff (n+1) c = cutoffCoeff (n+1) (y.val - z.val)
    dsimp only [c]
    rw [initial_coeff ν hν b n, initial_coeff ν hν a n, ha, hb]
    funext k i
    by_cases hk : k ∈ cutoffModes (n+1) <;> simp [cutoffCoeff, hk]
  have hle : ‖finiteSobolev 1 (n+1) c‖ ≤ ‖y - z‖ := by
    rw [hid]
    exact torusSobolevCutoff_norm_le 1 (n+1) (y - z)
  rw [dist_eq_norm]
  have hbnd := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [finiteSobolev_H1_norm_sq] at hbnd
  exact (le_add_of_nonneg_left (coefficientEnergy_nonneg (n+1) c)).trans hbnd

/-- The exact joint condition consumed by the existing compact-cover lemma. -/
theorem joint_of_realized {ν R : ℝ} {hν : 0 < ν}
    (P : CompactRestart ν hν R H1) (hp : Realized P) (hnse : NSE_B ν) :
    P.Joint := by
  intro z hz
  let a := P.project 0 z
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[P.K] z
  haveI : (𝓝[P.K] z).NeBot := nhdsWithin_neBot_of_mem hz
  have hn : Tendsto (fun v : ℕ × H1 => v.1) l atTop := tendsto_fst
  have hy : Tendsto (fun v : ℕ × H1 => v.2) l (𝓝[P.K] z) := tendsto_snd
  have hd : Tendsto (fun v : ℕ × H1 => dist v.2 z ^ 2) l (𝓝 0) := by
    have ht := tendsto_iff_dist_tendsto_zero.mp (hy.mono_right nhdsWithin_le_nhds)
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using ht.pow 2
  refine moving_action (l := l) (hν := hν) hnse a (fun v : ℕ × H1 => v.1)
    (fun v => P.project v.1 v.2) hn ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => coefficientDissipation_nonneg _ _) ?_ hd
  filter_upwards [hy.eventually self_mem_nhdsWithin] with v hv
  exact initial_distance ν hν a (P.project v.1 v.2) v.1 z v.2 (hp z hz 0) (hp v.2 hv v.1)

end T3Liouville.R89
end
