import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX39

/-! BX40. Arithmetic propagation and decay of the bound (91), then the
winding reduction (92)–(93). The analytic inputs are local estimates,
an argument principle for homotopic curves, and isolating squares. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Winding
open Filter Topology

def coeffError (d n : ℕ) : ℝ :=
  4 * 5^d * (1/8 : ℝ)^n + 16 * 2^d * ((4 * (n : ℝ) + 1) * (1/81 : ℝ)^n)

def jetSum (r : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n+1), (4*r)^j

def tail (D d : ℕ) (r R : ℝ) (n : ℕ) : ℝ :=
  (D : ℝ) * 3^d * (5/(1-R))^(d+1) * (r/R)^(n+1) / (1-r/R)

def error (D d : ℕ) (r R : ℝ) (n : ℕ) : ℝ :=
  coeffError d n * jetSum r n + tail D d r R n

private theorem linear_bound (n : ℕ) : 4 * (n : ℝ) + 1 ≤ 5^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem coeffError_bound (d n : ℕ) :
    coeffError d n ≤ (4 * 5^d + 16 * 2^d) * (1/8 : ℝ)^n := by
  have h : (4 * (n : ℝ) + 1) * (1/81 : ℝ)^n ≤ (1/8 : ℝ)^n := by
    refine le_trans (mul_le_mul_of_nonneg_right (linear_bound n) (by positivity)) ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
  unfold coeffError
  rw [add_mul (4 * (5 : ℝ)^d) (16 * 2^d)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

theorem jetSum_bound {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (n : ℕ) :
    jetSum r n ≤ 2 * 4^n := by
  unfold jetSum
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (4*r)^(n+1) ≤ 4^(n+1) := pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [pow_succ (4 : ℝ)] at h ⊢
    linarith [show (0 : ℝ) ≤ 4^n by positivity]

theorem jet_decay (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    Tendsto (fun n => coeffError d n * jetSum r n) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul
      ((4 * (5 : ℝ)^d + 16 * 2^d) * 2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    change 0 ≤ coeffError d n * jetSum r n
    exact mul_nonneg (by unfold coeffError; positivity)
      (by unfold jetSum; exact Finset.sum_nonneg fun j _ => by positivity)
  · intro n
    change coeffError d n * jetSum r n ≤ (4 * 5^d + 16 * 2^d) * 2 * (1/2 : ℝ)^n
    refine (mul_le_mul (coeffError_bound d n) (jetSum_bound hr hu n)
      (by unfold jetSum; exact Finset.sum_nonneg fun j _ => by positivity)
      (by positivity)).trans (le_of_eq ?_)
    rw [show (1/2 : ℝ) = 1/8 * 4 by norm_num, mul_pow]
    ring

theorem error_decay (D d : ℕ) {r R : ℝ} (hr : 0 < r) (hs : r < R) (hu : R < 1) :
    Tendsto (error D d r R) atTop (𝓝 0) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr.le (hr.trans hs).le) ((div_lt_one (hr.trans hs)).mpr hs)
  have ht := ((hq.mul_const (r/R)).const_mul
    ((D : ℝ) * 3^d * (5/(1-R))^(d+1))).div_const (1-r/R)
  have h := (jet_decay d hr.le (hs.trans hu).le).add ht
  change Tendsto (fun n => error D d r R n) atTop (𝓝 0)
  simpa only [error, tail, pow_succ (r/R), zero_mul, mul_zero, zero_div, add_zero] using h

/-- The Cauchy coefficient error, weighted by z^j, and the true Taylor
tail are separate hypotheses. This step sums them uniformly in |z|≤r. -/
theorem error_estimate (D d n : ℕ) (r R : ℝ) (f p : ℂ) (a : ℕ → ℂ)
    (ht : ‖(f-p) - ∑ j ∈ Finset.range (n+1), a j‖ ≤ tail D d r R n)
    (hc : ∀ j ≤ n, ‖a j‖ ≤ coeffError d n * (4*r)^j) :
    ‖f-p‖ ≤ error D d r R n := by
  let s := ∑ j ∈ Finset.range (n+1), a j
  have hj : ‖s‖ ≤ coeffError d n * jetSum r n := by
    unfold jetSum
    rw [Finset.mul_sum]
    exact (norm_sum_le (Finset.range (n+1)) a).trans (Finset.sum_le_sum fun j hj =>
      hc j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  calc
    ‖f-p‖ = ‖s + ((f-p)-s)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖s‖ + ‖(f-p)-s‖ := norm_add_le _ _
    _ ≤ error D d r R n := add_le_add hj ht

/-- A common ball avoiding zero controls every intermediate curve. -/
theorem segment_ne_zero (x y c : ℂ) (e : ℝ)
    (hx : ‖x-c‖ ≤ e) (hy : ‖y-c‖ ≤ e) (hc : e < ‖c‖)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t) • x + t • y ≠ 0 := by
  intro h
  have he : (1-t) • (x-c) + t • (y-c) = -c := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, h, ← add_smul, sub_add_cancel,
      one_smul, zero_sub]
  have hb := norm_add_le ((1-t) • (x-c)) (t • (y-c))
  rw [he, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg ht] at hb
  exact hc.not_ge (hb.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left hy ht)).trans (le_of_eq (by ring))))

/-- One square, with n and h indexing degree and subdivision.
meshCost is L times the segment length. The argument principle only
applies after exclusion of zero along the explicit homotopy. -/
structure Square where
  D : ℕ
  d : ℕ
  r : ℝ
  R : ℝ
  r_pos : 0 < r
  nested : r < R
  inside : R < 1
  boundary : Set ℂ
  f : ℂ → ℂ
  poly : ℕ → ℂ → ℂ
  vertices : ℕ → Finset ℂ
  vertex : ℕ → ℂ → ℂ
  chord : ℕ → ℕ → ℂ → ℂ
  meshCost : ℕ → ℕ → ℝ
  wind : ℕ → ℕ → ℤ
  zeros : ℕ
  vertex_mem : ∀ h z, z ∈ boundary → vertex h z ∈ vertices h
  on_boundary : ∀ h u, u ∈ vertices h → u ∈ boundary
  local_estimates : ∀ n, 1 ≤ n → ∀ z ∈ boundary, ∃ a : ℕ → ℂ,
    ‖(f z - poly n z) - ∑ j ∈ Finset.range (n+1), a j‖ ≤ tail D d r R n ∧
    ∀ j ≤ n, ‖a j‖ ≤ coeffError d n * (4*r)^j
  mesh_small : ∀ n, 1 ≤ n → ∀ δ : ℝ, 0 < δ → ∃ h, 1 ≤ h ∧ meshCost n h < δ
  variation : ∀ n h, 1 ≤ n → 1 ≤ h → ∀ z ∈ boundary,
    ‖poly n z - poly n (vertex h z)‖ ≤ meshCost n h
  chord_bound : ∀ n h, 1 ≤ n → 1 ≤ h → ∀ z ∈ boundary,
    ‖chord n h z - poly n (vertex h z)‖ ≤ meshCost n h
  argument : ∀ n h, 1 ≤ n → 1 ≤ h →
    (∀ z ∈ boundary, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1-t) • f z + t • chord n h z ≠ 0) →
    wind n h = (zeros : ℤ)

namespace Square
variable (S : Square)

theorem approx (n : ℕ) (hn : 1 ≤ n) (z : ℂ) (hz : z ∈ S.boundary) :
    ‖S.f z - S.poly n z‖ ≤ error S.D S.d S.r S.R n := by
  obtain ⟨a, ht, hc⟩ := S.local_estimates n hn z hz
  exact error_estimate S.D S.d n S.r S.R (S.f z) (S.poly n z) a ht hc

def radius (n h : ℕ) := error S.D S.d S.r S.R n + S.meshCost n h

def clear (n h : ℕ) : Prop :=
  ∀ u ∈ S.vertices h, S.radius n h ^ 2 < ‖S.poly n u‖ ^ 2

def passes (n h : ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ h ∧ S.clear n h ∧ 1 ≤ S.wind n h

theorem wind_exact {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) (hs : S.clear n h) :
    S.wind n h = (S.zeros : ℤ) := by
  apply S.argument n h hn hh
  intro z hz t ht hu
  have he := S.approx n hn z hz
  have h₀ := (norm_nonneg _).trans he
  have hc : S.radius n h < ‖S.poly n (S.vertex h z)‖ := by
    apply lt_of_not_ge
    intro hle
    exact (hs _ (S.vertex_mem h z hz)).not_ge (pow_le_pow_left₀ (norm_nonneg _) hle 2)
  refine segment_ne_zero _ _ _ _ ?_ ?_ hc t ht hu
  · rw [← sub_add_sub_cancel (S.f z) (S.poly n z) (S.poly n (S.vertex h z))]
    exact (norm_add_le _ _).trans (add_le_add he (S.variation n h hn hh z hz))
  · exact (S.chord_bound n h hn hh z hz).trans (le_add_of_nonneg_left h₀)

theorem sound {n h : ℕ} (hp : S.passes n h) : 0 < S.zeros := by
  obtain ⟨hn, hh, hs, hw⟩ := hp
  rw [S.wind_exact hn hh hs] at hw
  omega

theorem complete (hpos : 0 < S.zeros) (η : ℝ) (hη : 0 < η)
    (hm : ∀ z ∈ S.boundary, η ≤ ‖S.f z‖) : ∃ n h, S.passes n h := by
  have hd := error_decay S.D S.d S.r_pos S.nested S.inside
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((tendsto_order.1 hd).2 (η/3) (by positivity))).exists
  obtain ⟨h, hh, hδ⟩ := S.mesh_small n hn (η/3) (by positivity)
  have hc : S.clear n h := by
    intro u hu'
    have hu := S.on_boundary h u hu'
    have h1 := norm_add_le (S.f u - S.poly n u) (S.poly n u)
    rw [sub_add_cancel] at h1
    have hmin := hm _ hu
    have h2 := S.approx n hn _ hu
    have h3 := S.variation n h hn hh u hu
    have hn0 := (norm_nonneg _).trans h2
    have hm0 := (norm_nonneg _).trans h3
    have hr : 0 ≤ S.radius n h := add_nonneg hn0 hm0
    have hl : S.radius n h < ‖S.poly n u‖ := by
      unfold radius
      linarith
    nlinarith
  refine ⟨n, h, hn, hh, hc, ?_⟩
  rw [S.wind_exact hn hh hc]
  omega

end Square

/-- Exclusion (93) for an indexed family of valid squares. -/
theorem no_certificate_iff {ι : Type*} (S : ι → Square) (Line : Prop)
    (chart : ∀ i, 0 < (S i).zeros → ¬ Line)
    (isolate : ¬ Line → ∃ i, 0 < (S i).zeros ∧
      ∃ η : ℝ, 0 < η ∧ ∀ z ∈ (S i).boundary, η ≤ ‖(S i).f z‖) :
    Line ↔ ¬ ∃ i n h, (S i).passes n h := by
  constructor
  · rintro hl ⟨i, n, h, hp⟩
    exact chart i ((S i).sound hp) hl
  · intro hx
    by_contra hf
    obtain ⟨i, hp, η, hη, hm⟩ := isolate hf
    exact hx ⟨i, (S i).complete hp η hη hm⟩

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Winding
end
