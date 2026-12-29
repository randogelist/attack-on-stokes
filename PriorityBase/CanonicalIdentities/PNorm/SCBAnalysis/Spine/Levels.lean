import PNorm.SCBAnalysis.Spine.Spectrum

/-!
# Basic bounds and the constant probe for (231)

The upper bound uses absolute weights and allows a sample count of zero.
The lower bound for an empty cone mask uses a nonempty constant list.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace PNorm.SCBAnalysis.Spectrum
variable (S : Spectrum)

theorem abs_probe_le_one (P : ℕ) (Y : ℝ)
    (nodes : Fin (S.sampleCount P Y) → Node P) (k : Mode) :
    |S.probe P Y nodes k| ≤ 1 := by
  by_cases hz : (S.sampleCount P Y : ℝ) = 0
  · rw [probe, hz, div_zero, abs_zero]
    exact zero_le_one
  have hc : 0 < (S.sampleCount P Y : ℝ) :=
    lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hz)
  rw [probe, abs_div, abs_of_pos hc, div_le_iff₀ hc, one_mul]
  calc
    |∑ i, wave P (nodes i) k| ≤ ∑ i, |wave P (nodes i) k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (S.sampleCount P Y), (1 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro i _
      exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    _ = (S.sampleCount P Y : ℝ) := by simp

def weightMass (P : ℕ) : ℝ :=
  ∑ a ∈ S.cones, ∑ k ∈ S.modes a P, |S.weight a P k|

theorem weightMass_nonneg (P : ℕ) : 0 ≤ S.weightMass P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mean_probe_le {a P : ℕ} (ha : a ∈ S.cones) (Y : ℝ)
    (nodes : Fin (S.sampleCount P Y) → Node P) :
    S.mean a P (S.probe P Y nodes) ≤ S.weightMass P / (P : ℝ) ^ 3 := by
  unfold mean
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    ∑ k ∈ S.modes a P, S.weight a P k * S.probe P Y nodes k ≤
        ∑ k ∈ S.modes a P, |S.weight a P k| := by
      refine Finset.sum_le_sum ?_
      intro k _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (S.abs_probe_le_one P Y nodes k)
    _ ≤ S.weightMass P := by
      unfold weightMass
      exact Finset.single_le_sum
        (f := fun b => ∑ k ∈ S.modes b P, |S.weight b P k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ha

def levelCap (P : ℕ) : ℝ :=
  S.weightMass P / (P : ℝ) ^ 3 * (2 * (P : ℝ))

theorem levelCap_nonneg (P : ℕ) : 0 ≤ S.levelCap P :=
  mul_nonneg (div_nonneg (S.weightMass_nonneg P) (by positivity)) (by positivity)

theorem feasible_le_levelCap {P d : ℕ} {Y : ℝ} (hP : 0 < P)
    (hf : S.feasible231 P d Y) : Y ≤ S.levelCap P := by
  obtain ⟨a, ha, nodes, hmean, _⟩ := hf
  have hp : 0 < 2 * (P : ℝ) := by positivity
  exact (div_le_iff₀ hp).mp (hmean.trans (S.mean_probe_le ha Y nodes))

theorem level_le_cap {P d : ℕ} {Y : ℝ} (hP : 0 < P)
    (h : Y ∈ S.levels P d) : Y ≤ S.levelCap P := by
  rcases h with h | ⟨_, hf⟩
  · rw [h]
    exact S.levelCap_nonneg P
  · exact S.feasible_le_levelCap hP hf

theorem levels_bddAbove {P : ℕ} (d : ℕ) (hP : 0 < P) :
    BddAbove (S.levels P d) :=
  ⟨S.levelCap P, fun _ h => S.level_le_cap hP h⟩

theorem E_le_levelCap {P : ℕ} (d : ℕ) (hP : 0 < P) :
    S.E P d ≤ S.levelCap P := by
  have hz : (0 : ℝ) ∈ S.levels P d := Or.inl rfl
  unfold E
  exact max_le (S.levelCap_nonneg P)
    (csSup_le ⟨0, hz⟩ (fun _ h => S.level_le_cap hP h))

theorem E_ge {P d : ℕ} {Y : ℝ} (hP : 0 < P)
    (hY : ∃ j : ℕ, Y = (2 : ℝ) ^ j) (hf : S.feasible231 P d Y) :
    Y ≤ S.E P d := by
  have h : Y ∈ S.levels P d := Or.inr ⟨hY, hf⟩
  exact (le_csSup (S.levels_bddAbove d hP) h).trans (le_max_right _ _)

def zeroNode (P : ℕ) (hP : 0 < P) : Node P :=
  ⟨fun _ => ⟨0, pow_pos hP 4⟩, ⟨0, pow_pos hP 4⟩⟩

theorem probe_zeroNode {P : ℕ} {Y : ℝ} (hP : 0 < P)
    (hc : 0 < S.sampleCount P Y) :
    S.probe P Y (fun _ => zeroNode P hP) = fun _ => 1 := by
  have hne : (S.sampleCount P Y : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  funext k
  have hsum : (∑ _i : Fin (S.sampleCount P Y), wave P (zeroNode P hP) k) =
      (S.sampleCount P Y : ℝ) := by
    simp [wave, zeroNode]
  unfold probe
  rw [hsum]
  exact div_self hne

theorem E_ge_of_no_selected {P d a : ℕ} {Y : ℝ}
    (hP : 0 < P) (hc : 0 < S.sampleCount P Y) (ha : a ∈ S.cones)
    (hnone : ∀ k, ¬ S.selected a P d k)
    (hm : Y / (2 * (P : ℝ)) ≤ S.mean a P (fun _ => 1))
    (hY : ∃ j : ℕ, Y = (2 : ℝ) ^ j) : Y ≤ S.E P d := by
  apply S.E_ge hP hY
  have hmean : Y / (2 * (P : ℝ)) ≤ S.mean a P (S.probe P Y (fun _ => zeroNode P hP)) := by
    rw [S.probe_zeroNode hP hc]
    exact hm
  exact ⟨a, ha, fun _ => zeroNode P hP, hmean, fun k hk => (hnone k hk).elim⟩

/-- Every sufficiently heavy cone on a passing shell contains an actual
verified and missed image. No information on fluid production is inferred. -/
theorem exists_selected_of_pass {P d a : ℕ} {C Y : ℝ}
    (hp : S.passes C d) (hmem : P ∈ S.shells d)
    (hc : 0 < S.sampleCount P Y) (ha : a ∈ S.cones)
    (hm : Y / (2 * (P : ℝ)) ≤ S.mean a P (fun _ => 1))
    (hY : ∃ j : ℕ, Y = (2 : ℝ) ^ j) (hbig : C * q d ^ 2 < Y) :
    ∃ k, S.selected a P d k := by
  have hP : 0 < P := by
    obtain ⟨j, hj⟩ := ((S.shell_spec d P).mp hmem).1
    rw [hj]
    exact pow_pos (by decide) _
  have htot : S.E P d ≤ S.total d :=
    Finset.single_le_sum (f := fun p => S.E p d) (fun p _ => S.E_nonneg p d) hmem
  by_contra hn
  have hnone : ∀ k, ¬ S.selected a P d k := fun k hk => hn ⟨k, hk⟩
  exact (not_lt_of_ge ((S.E_ge_of_no_selected hP hc ha hnone hm hY).trans
    (htot.trans hp))) hbig

end PNorm.SCBAnalysis.Spectrum
end
