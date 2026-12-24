import «main»
import IsingCriticality.Identification

open Filter Topology

namespace IsingMatching

structure BondAnalyticalModel where
  W : ℕ → ℝ → ℝ
  theta : ℝ → ℝ
  Phi : ℕ → ℝ → ℝ
  Z : ℕ → ℝ → ℝ
  C : ℕ → ℝ → ℝ
  anchor : ℕ → ℝ

noncomputable def BondAnalyticalModel.root (M : BondAnalyticalModel) (n : ℕ) : ℝ :=
  IsingCriticality.probabilityOfActivity (M.Phi n 1)

noncomputable def BondAnalyticalModel.value (M : BondAnalyticalModel) : ℝ :=
  limUnder atTop M.root

noncomputable def BondAnalyticalModel.F (M : BondAnalyticalModel) (n : ℕ) (v : ℝ) : ℝ :=
  ((n : ℝ) + 2) * M.C n v - M.Z n v

structure BondAnalyticalSound (M : BondAnalyticalModel) : Prop where
  theta_mono : MonotoneOn M.theta (Set.Icc 0 1)
  theta_nonneg : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ M.theta p
  theta_zero : M.theta 0 = 0
  theta_one : M.theta 1 = 1
  pc_pos : 0 < IsingCriticality.pcInf M.theta
  pc_lt_one : IsingCriticality.pcInf M.theta < 1
  activity_nonneg : ∀ n, 0 ≤ M.Phi n 1
  partition_pos : ∀ n, 0 < M.Z n (M.Phi n 1)
  observable : ∀ n, M.W n (M.root n) = M.C n (M.Phi n 1) / M.Z n (M.Phi n 1)
  anchor_eq : ∀ n, M.Phi n 0 = M.anchor n
  homotopy : ∀ n z, M.F n (M.Phi n z) = (1-z) * M.F n (M.anchor n)
  finite_mono : ∀ n, MonotoneOn (M.W n) (Set.Icc 0 1)
  subcritical_decay : ∀ p : ℝ, 0 < p → p < IsingCriticality.pcInf M.theta →
    ∃ K : ℝ, ∀ᶠ n in atTop, M.W n p ≤ K / ((n : ℝ) + 2)^2
  finite_domination : ∀ n p, p ∈ Set.Icc 0 1 → M.theta p ≤ M.W n p

theorem BOND_MODEL_ROOT (M : BondAnalyticalModel) (H : BondAnalyticalSound M) (n : ℕ) :
    M.W n (M.root n) = IsingCriticality.rootLevel n := by
  have hf := H.homotopy n 1
  simp [BondAnalyticalModel.F] at hf
  rw [H.observable n]
  unfold IsingCriticality.rootLevel
  apply (div_eq_div_iff (ne_of_gt (H.partition_pos n)) (by positivity)).mpr
  linarith

theorem BOND_MODEL_CONVERGENCE (M : BondAnalyticalModel) (H : BondAnalyticalSound M) :
    Tendsto M.root atTop (𝓝 (IsingCriticality.pcInf M.theta)) := by
  apply IsingCriticality.finiteRoots_tendsto_pcInf M.W M.theta M.root H.theta_mono
  · exact ⟨1, by norm_num, by rw [H.theta_one]; norm_num⟩
  · exact H.pc_pos
  · exact H.pc_lt_one
  · intro n
    have hh := IsingCriticality.probabilityOfActivity_mem_Ico (H.activity_nonneg n)
    exact ⟨hh.1, hh.2.le⟩
  · exact H.finite_mono
  · exact BOND_MODEL_ROOT M H
  · exact H.subcritical_decay
  · exact H.finite_domination

theorem BOND_MODEL_IDENTIFICATION (M : BondAnalyticalModel) (H : BondAnalyticalSound M) :
    M.value = IsingCriticality.pcInf M.theta :=
  (BOND_MODEL_CONVERGENCE M H).limUnder_eq

theorem BOND_REMOTE_DEFINITION_EQ (M : BondAnalyticalModel) (H : BondAnalyticalSound M) :
    IsingCriticality.pcInf M.theta = externalBond M.theta := by
  let S := {p : ℝ | p ∈ Set.Icc 0 1 ∧ M.theta p = 0}
  have hs : S.Nonempty := ⟨0, by norm_num, H.theta_zero⟩
  have hb : BddAbove S := ⟨1, fun _ hp => hp.1.2⟩
  have hn : {p : ℝ | p ∈ Set.Icc 0 1 ∧ 0 < M.theta p}.Nonempty :=
    ⟨1, by norm_num, by rw [H.theta_one]; norm_num⟩
  change IsingCriticality.pcInf M.theta = sSup S
  apply le_antisymm
  · by_contra hh
    have hlt : sSup S < IsingCriticality.pcInf M.theta := lt_of_not_ge hh
    let p := (sSup S + IsingCriticality.pcInf M.theta) / 2
    have h0 : 0 ≤ sSup S := le_csSup hb ⟨by norm_num, H.theta_zero⟩
    have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> dsimp [p] <;> linarith [H.pc_lt_one]
    have hz := IsingCriticality.theta_zero_below_pcInf M.theta hp (H.theta_nonneg p hp)
      (show p < IsingCriticality.pcInf M.theta by dsimp [p]; linarith)
    have hle : p ≤ sSup S := le_csSup hb ⟨hp, hz⟩
    dsimp [p] at hle
    linarith
  · apply csSup_le hs
    intro p hp
    by_contra hh
    have hpos := IsingCriticality.theta_positive_above_pcInf M.theta H.theta_mono hn hp.1 (lt_of_not_ge hh)
    rw [hp.2] at hpos
    exact (lt_irrefl 0) hpos

theorem BOND_ANALYTICAL_REMOTE_MATCH (M : BondAnalyticalModel) (H : BondAnalyticalSound M)
    (bondTheta : ℝ → ℝ) (hphysical : M.theta = bondTheta) :
    M.value = externalBond bondTheta := by
  rw [← hphysical]
  exact (BOND_MODEL_IDENTIFICATION M H).trans (BOND_REMOTE_DEFINITION_EQ M H)

end IsingMatching
