import MasterPackage.GPTraceMomentRib

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.ScalarGPDefect_uncompiled

open SectorIdentity
open GPTraceMomentRib

/-! UNCOMPILED. A bounded finite diagonal defect metrizes countable
coordinatewise convergence, including along arbitrary cofinal cutoffs.
No uniform boundedness of the original moments is required. -/

def budget (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

def weight (m : ℕ) : ℝ :=
  1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))

theorem budget_pos (m : ℕ) : 0 < budget m := by
  unfold budget
  positivity

theorem weight_pos (m : ℕ) : 0 < weight m := by
  unfold weight
  positivity

theorem weight_eq_budget_sub (m : ℕ) :
    weight m = budget m - budget (m + 1) := by
  unfold weight budget
  push_cast
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
  field_simp [h1, h2] <;> ring

def weightedPrefix (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, weight m * e m

theorem weightedPrefix_succ (e : ℕ → ℝ) (n : ℕ) :
    weightedPrefix e (n + 1) = weightedPrefix e n + weight n * e n := by
  unfold weightedPrefix
  rw [Finset.sum_range_succ]

theorem weightedPrefix_nonneg (e : ℕ → ℝ)
    (he : ∀ m, 0 ≤ e m) (n : ℕ) : 0 ≤ weightedPrefix e n :=
  Finset.sum_nonneg (fun m _ => mul_nonneg (weight_pos m).le (he m))

theorem weightedPrefix_tail_le (e : ℕ → ℝ) (he : ∀ m, e m ≤ 1)
    (k n : ℕ) (hkn : k ≤ n) :
    weightedPrefix e n ≤ weightedPrefix e k + budget k - budget n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, weightedPrefix_succ]
    have hi := ih (Nat.le_add_right k j)
    have hterm :
        weight (k + j) * e (k + j) ≤
          budget (k + j) - budget (k + j + 1) := by
      calc
        weight (k + j) * e (k + j) ≤ weight (k + j) := by
          simpa using mul_le_mul_of_nonneg_left
            (he (k + j)) (weight_pos (k + j)).le
        _ = budget (k + j) - budget (k + j + 1) :=
          weight_eq_budget_sub (k + j)
    calc
      weightedPrefix e (k + j) + weight (k + j) * e (k + j) ≤
          (weightedPrefix e k + budget k - budget (k + j)) +
            (budget (k + j) - budget (k + j + 1)) :=
        add_le_add hi hterm
      _ = weightedPrefix e k + budget k - budget (Nat.succ (k + j)) := by
        rw [Nat.succ_eq_add_one]
        ring

def clippedError (x y : ℝ) : ℝ := min 1 (dist x y)

theorem clippedError_nonneg (x y : ℝ) : 0 ≤ clippedError x y :=
  le_min (by norm_num) dist_nonneg

theorem clippedError_le_one (x y : ℝ) : clippedError x y ≤ 1 :=
  min_le_left _ _

theorem clippedError_le_dist (x y : ℝ) : clippedError x y ≤ dist x y :=
  min_le_right _ _

theorem clippedError_tendsto {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun r => clippedError (f r) a) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := h ε hε
  refine ⟨R, fun r hr => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (clippedError_nonneg _ _)]
  exact (clippedError_le_dist _ _).trans_lt (hR r hr)

def movingDefect (cut : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (a : ℕ → ℝ) (r : ℕ) : ℝ :=
  weightedPrefix (fun m => clippedError (f r m) (a m)) (cut r)

theorem movingDefect_nonneg (cut : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (a : ℕ → ℝ) (r : ℕ) : 0 ≤ movingDefect cut f a r :=
  weightedPrefix_nonneg _ (fun m => clippedError_nonneg _ _) _

theorem movingDefect_le_one (cut : ℕ → ℕ) (f : ℕ → ℕ → ℝ)
    (a : ℕ → ℝ) (r : ℕ) : movingDefect cut f a r ≤ 1 := by
  have h := weightedPrefix_tail_le
    (fun m => clippedError (f r m) (a m))
    (fun m => clippedError_le_one _ _) 0 (cut r) (Nat.zero_le _)
  have hz : weightedPrefix (fun m => clippedError (f r m) (a m)) 0 = 0 := by
    simp [weightedPrefix]
  rw [hz] at h
  have hb : budget 0 = 1 := by norm_num [budget]
  rw [hb, zero_add] at h
  exact h.trans (sub_le_self _ (budget_pos _).le)

theorem weighted_coordinate_le_movingDefect
    (cut : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (r m : ℕ) (hm : m < cut r) :
    weight m * clippedError (f r m) (a m) ≤ movingDefect cut f a r :=
  Finset.single_le_sum
    (fun j _ => mul_nonneg (weight_pos j).le (clippedError_nonneg _ _))
    (Finset.mem_range.mpr hm)

theorem fixed_prefix_tendsto_zero (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (h : ∀ m, Tendsto (fun r => f r m) atTop (𝓝 (a m)))
    (k : ℕ) :
    Tendsto (fun r => weightedPrefix
      (fun m => clippedError (f r m) (a m)) k) atTop (𝓝 0) := by
  have hs := tendsto_finset_sum (Finset.range k) (fun m _ =>
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => weight m) atTop (𝓝 (weight m))).mul
      (clippedError_tendsto (h m)))
  simpa [weightedPrefix] using hs

theorem COORDINATES_TO_MOVING_DEFECT_ZERO
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (h : ∀ m, Tendsto (fun r => f r m) atTop (𝓝 (a m))) :
    Tendsto (movingDefect cut f a) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have he : 0 < ε / 2 := by linarith
  have hb : Tendsto budget atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hb) (ε / 2) he
  have hbK := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (budget_pos K).le] at hbK
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp
    (fixed_prefix_tendsto_zero f a h K)) (ε / 2) he
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hc) K)
  refine ⟨max R J, ?_⟩
  intro r hr
  have hpre := hR r ((le_max_left R J).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (weightedPrefix_nonneg _ (fun m => clippedError_nonneg _ _) _)] at hpre
  have htail := weightedPrefix_tail_le
    (fun m => clippedError (f r m) (a m))
    (fun m => clippedError_le_one _ _) K (cut r)
    (hJ r ((le_max_right R J).trans hr))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (movingDefect_nonneg cut f a r)]
  change weightedPrefix (fun m => clippedError (f r m) (a m)) (cut r) < ε
  linarith [(budget_pos (cut r)).le]

theorem MOVING_DEFECT_ZERO_TO_COORDINATES
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (h : Tendsto (movingDefect cut f a) atTop (𝓝 0)) :
    ∀ m, Tendsto (fun r => f r m) atTop (𝓝 (a m)) := by
  intro m
  apply Metric.tendsto_atTop.2
  intro ε hε
  let δ : ℝ := min (1 / 2) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  have hw := weight_pos m
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp h) (weight m * δ) (mul_pos hw hδ)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hc) (m + 1))
  refine ⟨max R J, ?_⟩
  intro r hr
  have hd := hR r ((le_max_left R J).trans hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (movingDefect_nonneg cut f a r)] at hd
  have hm : m < cut r := lt_of_lt_of_le (Nat.lt_succ_self m)
    (hJ r ((le_max_right R J).trans hr))
  have hmul := (weighted_coordinate_le_movingDefect cut f a r m hm).trans_lt hd
  have hclip : clippedError (f r m) (a m) < δ := by
    nlinarith
  have hδhalf : δ ≤ (1 : ℝ) / 2 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  unfold clippedError at hclip
  by_cases hle : dist (f r m) (a m) ≤ 1
  · rw [min_eq_right hle] at hclip
    exact hclip.trans_le hδε
  · have hge : (1 : ℝ) ≤ dist (f r m) (a m) := le_of_lt (lt_of_not_ge hle)
    rw [min_eq_left hge] at hclip
    linarith

theorem MOVING_DEFECT_ZERO_IFF_COORDINATES
    (cut : ℕ → ℕ) (hc : Tendsto cut atTop atTop)
    (f : ℕ → ℕ → ℝ) (a : ℕ → ℝ) :
    Tendsto (movingDefect cut f a) atTop (𝓝 0) ↔
      ∀ m, Tendsto (fun r => f r m) atTop (𝓝 (a m)) :=
  ⟨MOVING_DEFECT_ZERO_TO_COORDINATES cut hc f a,
    COORDINATES_TO_MOVING_DEFECT_ZERO cut hc f a⟩

def sectorDefect (G : GPTraceMomentData) (s : MasterSector) (r : ℕ) : ℝ :=
  movingDefect id (G.traceMoment s) (G.targetTraceMoment s) r

theorem sectorDefect_nonneg (G : GPTraceMomentData) (s : MasterSector) (r : ℕ) :
    0 ≤ sectorDefect G s r :=
  movingDefect_nonneg id _ _ r

theorem sectorDefect_le_one (G : GPTraceMomentData) (s : MasterSector) (r : ℕ) :
    sectorDefect G s r ≤ 1 :=
  movingDefect_le_one id _ _ r

theorem GP_SECTOR_IFF_SCALAR_ZERO
    (G : GPTraceMomentData) (s : MasterSector) :
    GPTraceMomentAt G s ↔ Tendsto (sectorDefect G s) atTop (𝓝 0) :=
  (MOVING_DEFECT_ZERO_IFF_COORDINATES id tendsto_id
    (G.traceMoment s) (G.targetTraceMoment s)).symm

theorem COFINAL_GP_IFF_SCALAR_ZERO
    (G : GPTraceMomentData) (s : MasterSector)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    (∀ m, Tendsto (fun j => G.traceMoment s (φ j) m)
      atTop (𝓝 (G.targetTraceMoment s m))) ↔
    Tendsto (fun j => sectorDefect G s (φ j)) atTop (𝓝 0) :=
  (MOVING_DEFECT_ZERO_IFF_COORDINATES φ hφ
    (fun j m => G.traceMoment s (φ j) m) (G.targetTraceMoment s)).symm

theorem tendsto_zero_of_nonneg_le {f g : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (hle : ∀ n, f n ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := hg ε hε
  refine ⟨R, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf n)]
  have hd := hR n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((hf n).trans (hle n))] at hd
  exact (hle n).trans_lt hd

def jointDefect (G : GPTraceMomentData) (S : Finset MasterSector) (r : ℕ) : ℝ :=
  ∑ s ∈ S, sectorDefect G s r

theorem jointDefect_nonneg (G : GPTraceMomentData) (S : Finset MasterSector) (r : ℕ) :
    0 ≤ jointDefect G S r :=
  Finset.sum_nonneg (fun s _ => sectorDefect_nonneg G s r)

theorem JOINT_SCALAR_ZERO_IFF_GP
    (G : GPTraceMomentData) (S : Finset MasterSector) :
    Tendsto (jointDefect G S) atTop (𝓝 0) ↔
      ∀ s ∈ S, GPTraceMomentAt G s := by
  constructor
  · intro h s hs
    apply (GP_SECTOR_IFF_SCALAR_ZERO G s).mpr
    exact tendsto_zero_of_nonneg_le (sectorDefect_nonneg G s)
      (fun r => Finset.single_le_sum
        (fun t _ => sectorDefect_nonneg G t r) hs) h
  · intro h
    have hs := tendsto_finset_sum S (fun s hs =>
      (GP_SECTOR_IFF_SCALAR_ZERO G s).mp (h s hs))
    change Tendsto (fun r => ∑ s ∈ S, sectorDefect G s r) atTop (𝓝 0)
    simpa using hs

end MasterPackage.ScalarGPDefect_uncompiled
