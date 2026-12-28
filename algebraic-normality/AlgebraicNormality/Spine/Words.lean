import AlgebraicNormality.Spine.Core

noncomputable section
namespace AlgebraicNormality.Analytic

open Filter Finset Topology

set_option autoImplicit false

/-- Reading a tuple of consecutive blocks determines every digit of the long word. -/
theorem blocks_cap {b : ℕ} {hb : 2 ≤ b} {x : ℝ} {r m L : ℕ} (hr : 0 < r)
    {U : Finset ℕ}
    (hcap : ∀ w : Word b (r * m),
      (U.filter (fun i => digits hb x (r * m) i = w)).card ≤ L)
    (v : Fin m → Word b r) :
    (U.filter (fun i => blocks hb x r m i = v)).card ≤ L := by
  have hq (j : Fin (r * m)) : j.val / r < m := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    simpa only [Nat.mul_comm] using j.isLt
  let w : Word b (r * m) := fun j =>
    v ⟨j.val / r, hq j⟩ ⟨j.val % r, Nat.mod_lt _ hr⟩
  refine le_trans (Finset.card_le_card ?_) (hcap w)
  intro i hi
  obtain ⟨hiU, hiv⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hiU, ?_⟩
  funext j
  let q : Fin m := ⟨j.val / r, hq j⟩
  let s : Fin r := ⟨j.val % r, Nat.mod_lt _ hr⟩
  change digits hb x (r * m) i j = v q s
  rw [← congrFun (congrFun hiv q) s]
  apply Fin.ext
  change NormalNumber.digitSeq b x (i + j.val) =
    NormalNumber.digitSeq b x (i + r * (j.val / r) + j.val % r)
  rw [Nat.add_assoc, Nat.add_comm (r * (j.val / r)), Nat.mod_add_div]

/-- Recover the frequency in the original digit alphabet from the centered mean. -/
theorem wordFreq {b : ℕ} {hb : 2 ≤ b} {x : ℝ} {r : ℕ}
    (w : Fin r → ℕ) (hw : ∀ j, w j < b)
    (h : Tendsto (fun n => mean n (fun i =>
      (if digits hb x r i = (fun j => ⟨w j, hw j⟩) then (1 : ℝ) else 0) -
        1 / (b : ℝ) ^ r)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun i => ∀ j : Fin r,
        NormalNumber.digitSeq b x (i + j) = w j)).card : ℝ) / n)
      atTop (𝓝 (1 / (b : ℝ) ^ r)) := by
  let v : Word b r := fun j => ⟨w j, hw j⟩
  let c : ℝ := 1 / (b : ℝ) ^ r
  have heq (i : ℕ) : digits hb x r i = v ↔
      ∀ j : Fin r, NormalNumber.digitSeq b x (i + j) = w j := by
    constructor
    · intro hi j
      exact congrArg (fun z : Fin b => z.val) (congrFun hi j)
    · intro hi
      funext j
      exact Fin.ext (hi j)
  have hc : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hh := h.add hc
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hfilter : (range n).filter (fun i => digits hb x r i = v) =
      (range n).filter (fun i => ∀ j : Fin r, NormalNumber.digitSeq b x (i + j) = w j) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, heq]
  change (∑ i ∈ range n, ((if digits hb x r i = v then (1 : ℝ) else 0) - c)) /
    (n : ℝ) + c = _
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  field_simp
  <;> ring

/-- Every position carries the unique word of length zero. -/
theorem emptyFreq (b : ℕ) (x : ℝ) (w : Fin 0 → ℕ) :
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun i => ∀ j : Fin 0,
        NormalNumber.digitSeq b x (i + j) = w j)).card : ℝ) / n)
      atTop (𝓝 (1 / (b : ℝ) ^ 0)) := by
  rw [pow_zero, div_one]
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hfilter : (range n).filter (fun i => ∀ j : Fin 0,
      NormalNumber.digitSeq b x (i + j) = w j) = range n := by
    apply Finset.ext
    intro i
    rw [Finset.mem_filter]
    exact ⟨fun h => h.1, fun hi => ⟨hi, fun j => Fin.elim0 j⟩⟩
  rw [hfilter, Finset.card_range, div_self (by positivity : (n : ℝ) ≠ 0)]

end AlgebraicNormality.Analytic
end
