import Spine.Bridges.M11_1_Wired
import Spine.Bridges.M11_2
import Mathlib.Analysis.SpecificLimits.Basic

namespace AttackOnStokes.Bridges.M11_2

open Set Filter
open scoped Topology

noncomputable section

/-- Finite probabilities are the wired FK ratios of M11.1 at exactly radius R.
The physical infinite-volume threshold is supplied by the dossier. -/
def wiredContext (d : ℕ) (q pc : ℝ) : Context where
  critical := pc
  probability R p := (M11_1.wiredContext d R q).connection p /
    (M11_1.wiredContext d R q).partition p

private theorem bracket (ctx : Context) : step1 ctx := by
  intro sub super a b ha0 ha hb hb1
  obtain ⟨c, hc, hcR⟩ := super b ⟨hb, hb1⟩
  have left := (sub a ⟨ha0, ha⟩).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have right := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hc)
  filter_upwards [left, right, hcR] with R hl hr hcb
  exact ⟨(lt_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hl), hr.trans_le hcb⟩

theorem wired_conclusion (d : ℕ) (q pc : ℝ) : conclusion (wiredContext d q pc) := by
  let ctx := wiredContext d q pc
  refine ⟨bracket ctx, ?_⟩
  intro hpc sub super mono p hroot
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨a, ha₁, ha₂⟩ := exists_between (max_lt hpc.1 hl)
    obtain ⟨b, hb₁, hb₂⟩ := exists_between hpc.2
    have hbr := bracket ctx sub super a b ((le_max_left _ _).trans_lt ha₁) ha₂ hb₁ hb₂
    filter_upwards [hbr, eventually_ge_atTop 1] with R hb hR
    obtain ⟨hp, heq⟩ := hroot R hR
    have hap : a < p R := by
      by_contra! h
      have hm := mono R (show p R ∈ Icc 0 1 from ⟨hp.1.le, hp.2.le⟩)
        (show a ∈ Icc 0 1 from ⟨(le_max_left _ _).trans ha₁.le, (ha₂.trans hpc.2).le⟩) h
      exact hb.1.not_ge (heq ▸ hm)
    exact ((le_max_right _ _).trans_lt ha₁).trans hap
  · intro u hu
    obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_min hpc.2 hu)
    obtain ⟨a, ha₁, ha₂⟩ := exists_between hpc.1
    have hbr := bracket ctx sub super a b ha₁ ha₂ hb₁ (hb₂.trans_le (min_le_left _ _))
    filter_upwards [hbr, eventually_ge_atTop 1] with R hb hR
    obtain ⟨hp, heq⟩ := hroot R hR
    have hpb : p R < b := by
      by_contra! h
      have hm := mono R
        (show b ∈ Icc 0 1 from ⟨(hpc.1.trans hb₁).le, hb₂.le.trans (min_le_left _ _)⟩)
        (show p R ∈ Icc 0 1 from ⟨hp.1.le, hp.2.le⟩) h
      exact hb.2.not_ge (heq ▸ hm)
    exact hpb.trans (hb₂.trans_le (min_le_right _ _))

/-- The selected sequence exists by the finite FK root theorem at each positive radius. -/
theorem exists_wired_roots_tendsto {d : ℕ} {q pc : ℝ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hpc : pc ∈ Ioo (0:ℝ) 1) (sub : (wiredContext d q pc).subcritical)
    (super : (wiredContext d q pc).supercritical) (mono : (wiredContext d q pc).monotone) :
    ∃ p : ℕ → ℝ, (∀ R, 1 ≤ R → p R ∈ Ioo (0:ℝ) 1 ∧
      (wiredContext d q pc).probability R (p R) = 1 / ((R:ℝ)+1)) ∧ Tendsto p atTop (𝓝 pc) := by
  classical
  have existsRoot (R : ℕ) (hR : 1 ≤ R) : ∃ t ∈ Ioo (0:ℝ) 1,
      (wiredContext d q pc).probability R t = 1 / ((R:ℝ)+1) := by
    let box := M11_1.wiredContext d R q
    obtain ⟨hpos, roots⟩ := M11_1.wired_conclusion hd hR hq
    obtain ⟨t, ht, hrs⟩ := roots hd hR hq
    have hZ := hpos.2 t ⟨ht.1.le,ht.2.le⟩
    refine ⟨t, ht, ?_⟩
    change box.connection t / box.partition t = 1 / ((R:ℝ)+1)
    change ((R:ℝ)+1) * box.connection t = box.partition t at hrs
    apply (div_eq_div_iff (ne_of_gt hZ) (by positivity)).mpr
    simpa [mul_comm] using hrs
  let p (R : ℕ) := if h : 1 ≤ R then (existsRoot R h).choose else 0
  have hp (R : ℕ) (hR : 1 ≤ R) : p R ∈ Ioo (0:ℝ) 1 ∧
      (wiredContext d q pc).probability R (p R) = 1 / ((R:ℝ)+1) := by
    simpa [p,hR] using (existsRoot R hR).choose_spec
  exact ⟨p,hp,(wired_conclusion d q pc).2 hpc sub super mono p hp⟩

#print axioms wired_conclusion
#print axioms exists_wired_roots_tendsto

end
end AttackOnStokes.Bridges.M11_2
