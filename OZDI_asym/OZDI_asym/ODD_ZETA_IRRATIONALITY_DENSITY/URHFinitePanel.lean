import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHRowBounds
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailSamples
import Mathlib.Topology.Compactness.Compact

/-!
# Finite constraints with no prescribed odd values

The ambient cube is compact. At depth N, every inequality apart from
membership in the cube uses only coordinates strictly below N.
All row orders and difference orders below K may be discarded.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Set OZDIAsym.OddDensity
open scoped Topology

def Panel (K N : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ j, y j ∈ Set.Icc (0:ℝ) 1) ∧
  (∀ k, K ≤ k → k < N → ‖delta (directRow y) k‖ ≤ 2 / ((k:ℝ)+1)) ∧
  (∀ m, K ≤ m → m < N → ∀ r, r ≤ N →
    |partialRow y m r - 1/(3:ℝ)^(2*m+2)| ≤ rowError m r)

theorem centered_panel (K N : ℕ) : Panel K N centered := by
  have hc : ∀ j, centered j ∈ Set.Icc (0:ℝ) 1 := fun j =>
    ⟨centered_tail.1 j, (le_abs_self _).trans
      (nonneg_half_bound centered_tail.1 centered_half_rows j)⟩
  refine ⟨hc, ?_, fun m _ _ r _ => (partial_iff hc m).mp (centered_half_rows m) r⟩
  intro k _ _
  have he : directRow centered = (fun j : ℕ => riemannZeta (3 + 2 * (j:ℂ))) :=
    centered_direct_eq
  rw [he]
  exact major_bound k

theorem panel_limit {K : ℕ} {y : ℕ → ℝ} (h : ∀ N, Panel K N y) : y = centered := by
  have hc := (h 0).1
  apply tail_samples_unique
  refine ⟨fun j => (hc j).1, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop K] with m hm
    apply (partial_iff hc m).mpr
    intro r
    exact (h (m+r+1)).2.2 m hm (by omega) r (by omega)
  · have ht : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    unfold Vanishing
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (h (k+1)).2.1 k hk (Nat.lt_succ_self k)

private theorem panel_closed (K N : ℕ) : IsClosed {y | Panel K N y} := by
  have hd (k : ℕ) : Continuous (fun y : ℕ → ℝ => delta (directRow y) k) := by
    unfold delta directRow
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.add (continuous_apply j)))
  have hp (m r : ℕ) : Continuous (fun y : ℕ → ℝ => partialRow y m r) := by
    unfold partialRow
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  simp only [Panel, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun j => ?_) (IsClosed.inter ?_ ?_)
  · exact isClosed_Icc.preimage (continuous_apply j)
  · exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (hd k).norm continuous_const
  · exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun r => isClosed_iInter fun _ =>
        isClosed_le ((hp m r).sub continuous_const).abs continuous_const

theorem Panel.weaken {y : ℕ → ℝ} {K N M : ℕ} (h : Panel K M y) (hle : N ≤ M) :
    Panel K N y :=
  ⟨h.1, fun k hk hk' => h.2.1 k hk (hk'.trans_le hle),
    fun m hm hm' r hr => h.2.2 m hm (hm'.trans_le hle) r (hr.trans hle)⟩

theorem panel_open (K : ℕ) {U : Set (ℕ → ℝ)} (ho : IsOpen U) (hc : centered ∈ U) :
    ∃ N : ℕ, ∀ y, Panel K N y → y ∈ U := by
  by_contra! h
  let T (n : ℕ) := {y | Panel K n y} ∩ Uᶜ
  have hclosed (n : ℕ) : IsClosed (T n) := (panel_closed K n).inter ho.isClosed_compl
  have hcompact : IsCompact (T 0) := by
    have hc' : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (0:ℝ) 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact hc'.of_isClosed_subset (hclosed 0) (fun _ hy j _ => hy.1.1 j)
  have hsub (n : ℕ) : T (n+1) ⊆ T n :=
    fun _ hy => ⟨Panel.weaken hy.1 (Nat.le_succ n), hy.2⟩
  have hn (n : ℕ) : (T n).Nonempty := by
    obtain ⟨y,hy,hu⟩ := h n
    exact ⟨y,hy,hu⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hsub hn hcompact hclosed
  have ha := Set.mem_iInter.mp hy
  have he : y = centered := panel_limit (K := K) (fun n => (ha n).1)
  exact (ha 0).2 (he.symm ▸ hc)

def zeroExtend {N : ℕ} (x : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : j < N then x ⟨j,h⟩ else 0

/-- Prefix constraints never need a witness beyond the tested coordinates. -/
theorem Panel.truncate {K N : ℕ} {y : ℕ → ℝ} (h : Panel K N y) :
    Panel K N (zeroExtend (fun i : Fin N => y i.val)) := by
  let z := zeroExtend (fun i : Fin N => y i.val)
  have he (j : ℕ) (hj : j < N) : z j = y j := by simp [z, zeroExtend, hj]
  change Panel K N z
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < N
    · rw [he j hj]
      exact h.1 j
    simp [z, zeroExtend, hj]
  · intro k hk hk'
    have hδ : delta (directRow z) k = delta (directRow y) k := by
      unfold delta
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [directRow, directRow, he j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt hk')]
    rw [hδ]
    exact h.2.1 k hk hk'
  · intro m hm hm' r hr
    have hu : partialRow z m r = partialRow y m r := by
      unfold partialRow
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [he j ((Finset.mem_range.mp hj).trans_le hr)]
    rw [hu]
    exact h.2.2 m hm hm' r hr

#print axioms centered_panel
#print axioms panel_limit
#print axioms panel_open
#print axioms Panel.truncate

end Secondgen.Admission.OddURH

end
