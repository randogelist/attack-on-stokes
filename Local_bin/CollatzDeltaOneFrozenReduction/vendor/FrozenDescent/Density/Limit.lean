/- Adapted from Level.Descent.Density.Limit by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Powers

/-! Natural density and the finite-interval upper bound for every stable label. -/

@[expose] public section
namespace CollatzLocal.Descent
open Filter Topology
variable {F : ℕ → Prop} {p A : ℝ}

theorem cover_scale {j n : ℕ} (h : stretch j ≤ n) :
    ∃ t ≥ j, stretch t ≤ n ∧ n ≤ 3 * stretch t := by
  induction n,h using Nat.le_induction with
  | base => exact ⟨j,le_rfl,le_rfl,by omega⟩
  | succ n _ ih =>
    obtain ⟨t,ht,hl,hu⟩ := ih
    by_cases he : n+1 ≤ 3 * stretch t
    · exact ⟨t,ht,by omega,he⟩
    · have hp := stretch_pos t
      refine ⟨t+1,by omega,?_⟩
      rw [stretch_succ]
      omega

theorem from_powers (hf : Stable F)
    (h : Tendsto (fun t => average F (stretch t)) atTop (𝓝 p)) :
    Tendsto (average F) atTop (𝓝 p) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨j,hj⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 h _ (half_pos he)).and
    (stretch_top.eventually (uniform_average hf (half_pos he))))
  filter_upwards [eventually_ge_atTop (stretch j)] with n hn
  obtain ⟨t,ht,hl,hu⟩ := cover_scale hn
  obtain ⟨h1,h2⟩ := hj t ht
  rw [Real.dist_eq] at h1 ⊢
  refine lt_of_le_of_lt (abs_sub_le _ (average F (stretch t)) _) ?_
  linarith only [h1,h2 n hl (by omega)]

theorem stable_density (hf : Stable F) :
    ∃ p : ℝ, Tendsto (average F) atTop (𝓝 p) := by
  obtain ⟨L,_,ht⟩ := ledger_limit (m := 87000) hf le_rfl (by decide)
  exact ⟨_,from_powers hf (along_powers hf (by decide) ht)⟩

theorem density_budget (hf : Stable F) (ht : Tendsto (average F) atTop (𝓝 p))
    (hb : BandCost F A) :
    30000 * kappa * p ≤ A + 3.186 := by
  obtain ⟨m,_,hi,L,hL,hs⟩ := choose_ledger hf hb
  have eq : p = L / (5000 * kappa) :=
    tendsto_nhds_unique ht (from_powers hf (along_powers hf hi hs))
  have hp : 0 < kappa := lt_trans (by norm_num) kappa_lower
  rw [eq_div_iff (by positivity : (5000:ℝ)*kappa ≠ 0)] at eq
  linarith only [eq,hL]

theorem all_progressions (hf : Stable F) (ht : Tendsto (average F) atTop (𝓝 p))
    {u r : ℕ} (hr : r < u) :
    Tendsto (fun n : ℕ => progression F u r n / n) atTop (𝓝 p) := by
  have hp : 0 < u := by omega
  have h := (progression_error hf hr).ratio.div_const (u:ℝ)
  rw [zero_div] at h
  have hm : Tendsto (fun n => u*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hp) tendsto_id
  have ht' := h.add (ht.comp hm)
  rw [zero_add] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, average, Nat.cast_mul]
  field_simp
  <;> ring

end CollatzLocal.Descent
end
