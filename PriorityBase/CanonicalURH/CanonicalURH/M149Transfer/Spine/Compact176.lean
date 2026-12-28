import CanonicalURH.M149Transfer.Spine.Roots

/-! Compactness and preservation of the moving normalization in BX81. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter

theorem compact_eval176 {L : ℕ} (q : ℕ → Coeff L) (w : ℕ → ℂ) (z : ℂ) (C : ℝ)
    (hw : Tendsto w atTop (nhds z))
    (hb : ∀ᶠ j in atTop, mass (q j) ≤ C)
    (he : ∀ᶠ j in atTop, peval (q j) (w j) = 1) :
    ∃ p : Coeff L, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (q ∘ φ) atTop (nhds p) ∧ peval p z = 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  let u : ℕ → Coeff L := fun j => q (j + N)
  have hu : ∀ j, u j ∈ Metric.closedBall (0 : Coeff L) (|C| + 1) := by
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ |C| + 1)).mpr
    intro i
    have hm : mass (u j) ≤ C := hN (j + N) (by omega)
    have hi : ‖u j i‖ ^ 2 ≤ mass (u j) := by
      unfold mass
      exact Finset.single_le_sum (f := fun k => ‖u j k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith only [hi, hm, le_abs_self C, sq_nonneg (‖u j i‖ - 1/2)]
  obtain ⟨p, _, φ, hφ, hp⟩ :=
    (isCompact_closedBall (0 : Coeff L) (|C| + 1)).tendsto_subseq hu
  let ψ : ℕ → ℕ := fun j => φ j + N
  have hs : StrictMono ψ := by
    intro i j hij
    change φ i + N < φ j + N
    have h := hφ hij
    omega
  have hq : Tendsto (q ∘ ψ) atTop (nhds p) := hp
  refine ⟨p, ψ, hs, hq, ?_⟩
  have hc : Continuous (fun x : Coeff L × ℂ => peval x.1 x.2) := by
    unfold peval
    fun_prop
  have hv : Tendsto (fun j => peval (q (ψ j)) (w (ψ j))) atTop (nhds (peval p z)) :=
    (hc.tendsto (p, z)).comp (hq.prodMk_nhds (hw.comp hs.tendsto_atTop))
  have hone : Tendsto (fun j => peval (q (ψ j)) (w (ψ j))) atTop (nhds 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.tendsto_atTop.eventually he] with j hj
    exact hj.symm
  exact tendsto_nhds_unique hv hone

end UniversalRHTransfer
end
