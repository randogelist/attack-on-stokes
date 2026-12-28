import RiemannWetzel.Spine.Construction

/-!
# The centered zero divisor of ξ

Enumerate the upper occurrences in increasing order of imaginary part.
The second coordinate distinguishes repetitions of the same zero. The
enumeration takes a minimum of the remaining heights at each stage. Its
surjectivity follows from finiteness of every bounded band, even with ties.
-/
noncomputable section
namespace RiemannWetzel.XiZeros
open Set Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev Occ := {p : ℂ × ℕ // 0 < p.1.im ∧ p.2 < analyticOrderNatAt xi p.1}

def w (i : Occ) : ℂ := i.val.1 - half

theorem root_zero (i : Occ) : xi i.val.1 = 0 :=
  apply_eq_zero_of_analyticOrderNatAt_ne_zero
    (Nat.ne_of_gt ((Nat.zero_le i.val.2).trans_lt i.property.2))

theorem w_im_eq (i : Occ) : (w i).im = i.val.1.im := by simp [w, half]

theorem w_im (i : Occ) : 0 < (w i).im := by
  rw [w_im_eq]
  exact i.property.1

theorem w_ne (i : Occ) : w i ≠ 0 := by
  intro he
  have h := w_im i
  rw [he, Complex.zero_im] at h
  exact lt_irrefl _ h

theorem w_strip (i : Occ) : |(w i).re| ≤ 1 / 2 := by
  simpa [w, half] using xi_horizontal_bound (root_zero i)

theorem root_fiber (s : ℂ) (hs : 0 < s.im) :
    {i : Occ | i.val.1 = s}.Finite ∧
      {i : Occ | i.val.1 = s}.ncard = analyticOrderNatAt xi s := by
  let copy : Fin (analyticOrderNatAt xi s) → Occ :=
    fun j => ⟨(s, j.val), hs, j.isLt⟩
  have hc : Function.Injective copy := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Occ => k.val.2) h)
  have he : {i : Occ | i.val.1 = s} = range copy := by
    ext i
    constructor
    · rcases i with ⟨⟨u,n⟩,hu,hn⟩
      intro hi
      change u = s at hi
      subst u
      exact ⟨⟨n, hn⟩, rfl⟩
    · rintro ⟨j,rfl⟩
      rfl
  rw [he]
  exact ⟨finite_range copy, (ncard_range_of_injective hc).trans (Nat.card_fin _)⟩

theorem finite_height (T : ℝ) : {i : Occ | (w i).im ≤ T}.Finite := by
  have h : (⋃ s ∈ upperBand xi T, {i : Occ | i.val.1 = s}).Finite :=
    (xi_finiteBands T).biUnion (fun s hs => (root_fiber s hs.2.1).1)
  apply h.subset
  intro i hi
  change (w i).im ≤ T at hi
  rw [w_im_eq] at hi
  exact mem_iUnion.mpr ⟨i.val.1,
    mem_iUnion.mpr ⟨⟨root_zero i, i.property.1, hi⟩, rfl⟩⟩

theorem finite_le (R : ℝ) : {i : Occ | ‖w i‖ ≤ R}.Finite := by
  refine (finite_height R).subset fun i hi => ?_
  exact (le_abs_self (w i).im).trans ((Complex.abs_im_le_norm (w i)).trans hi)

/-- Reflection has derivative −1, so it preserves each analytic order. -/
theorem order_reflect (z : ℂ) :
    analyticOrderNatAt xi (half + -z) = analyticOrderNatAt xi (half + z) := by
  let g : ℂ → ℂ := fun u => 1 - u
  have ha : AnalyticAt ℂ g (half + z) := by unfold g; fun_prop
  have hd : HasDerivAt g (-1) (half + z) :=
    (hasDerivAt_id' (half + z)).const_sub 1
  have hn : deriv g (half + z) ≠ 0 := by rw [hd.deriv]; norm_num
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := xi) ha hn
  have hcomp : xi ∘ g = xi := funext xi_one_sub
  rw [hcomp, show g (half + z) = half + -z by unfold g half; ring] at h
  exact congrArg ENat.toNat h.symm

private theorem fiber_pos (z : ℂ) (hz : 0 < z.im) :
    {i : Occ | w i = z ∨ w i = -z}.Finite ∧
      {i : Occ | w i = z ∨ w i = -z}.ncard = analyticOrderNatAt xi (half + z) := by
  have he : {i : Occ | w i = z ∨ w i = -z} = {i : Occ | i.val.1 = half + z} := by
    ext i
    simp only [mem_setOf_eq]
    constructor
    · rintro (h|h)
      · rw [← h, w]
        ring
      · have ht := w_im i
        rw [h, Complex.neg_im] at ht
        linarith
    · intro h
      left
      rw [w, h, add_sub_cancel_left]
  rw [he]
  exact root_fiber _ (by simpa [half] using hz)

/-- Each opposite pair is represented by its upper occurrence. On the real
axis positivity of ξ makes both sides zero. -/
theorem fiber (z : ℂ) (_hz : z ≠ 0) :
    {i : Occ | w i = z ∨ w i = -z}.Finite ∧
      {i : Occ | w i = z ∨ w i = -z}.ncard = analyticOrderNatAt xi (half + z) := by
  rcases lt_trichotomy 0 z.im with h|h|h
  · exact fiber_pos z h
  · have hr : (z.re : ℂ) = z := Complex.ext rfl h
    have hn : xi (half + z) ≠ 0 := by
      simpa only [half, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, hr] using xi_real_nonzero (1 / 2 + z.re)
    have he : {i : Occ | w i = z ∨ w i = -z} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      have ht := w_im i
      rcases hi with hi | hi
      · rw [hi] at ht
        linarith
      · rw [hi, Complex.neg_im] at ht
        linarith
    rw [he]
    refine ⟨finite_empty, ?_⟩
    rw [ncard_empty, analyticOrderNatAt,
      (xi_analytic _ (mem_univ _)).analyticOrderAt_eq_zero.mpr hn, ENat.toNat_zero]
  · have ht := fiber_pos (-z) (by rw [Complex.neg_im]; exact neg_pos.mpr h)
    simpa only [order_reflect, neg_neg, or_comm] using ht

/-- A finite paired product grows at most polynomially on the positive ray.
The lower half of the ξ ray estimate rules this out. -/
theorem infinite_of_product (hp : ∀ z : ℂ, xi (half + z) = xi half * pairedFactors w z) :
    Infinite Occ := by
  by_contra hf
  letI : Finite Occ := not_infinite_iff_finite.mp hf
  letI := Fintype.ofFinite Occ
  let n := Fintype.card Occ
  let B : Occ → ℝ := fun i => 1 + (‖w i‖ ^ 2)⁻¹
  let M := ‖xi half‖ * ∏ i : Occ, B i
  have hB (i : Occ) : 0 < B i := by unfold B; positivity
  have hM : 0 < M :=
    mul_pos (norm_pos_iff.mpr xi_half_ne) (Finset.prod_pos fun i _ => hB i)
  obtain ⟨C, _, hg⟩ := xi_ray_growth
  have hbig := Real.tendsto_log_atTop.eventually
    (eventually_gt_atTop (2 * (C + |Real.log M| + 2 * (n : ℝ))))
  obtain ⟨r, hg', hr, hlog⟩ := (hg.and ((eventually_gt_atTop (1 : ℝ)).and hbig)).exists
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hsq : (1 : ℝ) ≤ r^2 := by nlinarith only [hr, sq_nonneg (r-1)]
  have hu : (xi ((1/2 + r : ℝ) : ℂ)).re ≤ M * (r^2)^n := by
    calc
      _ ≤ ‖xi ((1/2 + r : ℝ) : ℂ)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      _ = ‖xi half‖ * ∏ i : Occ, ‖1 - (r : ℂ)^2 / (w i)^2‖ := by
        have harg : ((1/2 + r : ℝ) : ℂ) = half + (r : ℂ) := by simp [half]
        rw [harg, hp, pairedFactors, tprod_fintype, norm_mul, norm_prod]
      _ ≤ ‖xi half‖ * ∏ i : Occ, (B i * r^2) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_)
          (norm_nonneg _)
        intro i _
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg hr₀.le,
          div_eq_mul_inv]
        unfold B
        linarith only [hsq]
      _ = M * (r^2)^n := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc]
  have hup := Real.log_le_log (xi_real_pos (1/2 + r)) hu
  rw [Real.log_mul hM.ne' (by positivity), Real.log_pow, Real.log_pow] at hup
  norm_num only [Nat.cast_ofNat] at hup
  have hM' := (le_abs_self (Real.log M)).trans (le_mul_of_one_le_right (abs_nonneg _) hr.le)
  have hl := (Real.log_le_sub_one_of_pos hr₀).trans (sub_le_self r zero_le_one)
  have hn := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n : ℝ) by positivity)
  have he := mul_lt_mul_of_pos_right hlog hr₀
  linarith only [hup, hM', hn, he, (abs_le.mp hg').1]

/-- The sequence can break ties arbitrarily. Strict increase is needed
only later, at the last occurrence of a distinct height. -/
theorem ordered (hi : Infinite Occ) :
    ∃ e : ℕ ≃ Occ, Monotone (fun n => (w (e n)).im) ∧
      Tendsto (fun n => (w (e n)).im) atTop atTop := by
  letI : Infinite Occ := hi
  let ht : Occ → ℝ := fun i => (w i).im
  letI : Northcott ht := ⟨finite_height⟩
  have pick (s : Finset Occ) : ∃ a : Occ, a ∉ s ∧ ∀ b : Occ, b ∉ s → ht a ≤ ht b := by
    obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finset s
    exact Northcott.exists_min_image ht {i | i ∉ s} ⟨x, hx⟩
  choose p hp hmin using pick
  let seen : ℕ → Finset Occ :=
    Nat.rec (motive := fun _ => Finset Occ) ∅ (fun _ s => insert (p s) s)
  let f : ℕ → Occ := fun n => p (seen n)
  have step (n : ℕ) : seen (n+1) = insert (f n) (seen n) := rfl
  have grow : Monotone seen := by
    apply monotone_nat_of_le_succ
    intro n
    rw [step]
    exact Finset.subset_insert _ _
  have fresh (n : ℕ) : f n ∉ seen n := hp (seen n)
  have older {n m : ℕ} (h : n < m) : f n ∈ seen m := by
    have hs : seen (n+1) ⊆ seen m := grow h
    exact hs (by rw [step]; exact Finset.mem_insert_self _ _)
  have hinj : Function.Injective f := by
    intro n m he
    rcases lt_trichotomy n m with h|h|h
    · have hmem := older h
      rw [he] at hmem
      exact (fresh m hmem).elim
    · exact h
    · have hmem := older h
      rw [← he] at hmem
      exact (fresh n hmem).elim
  have hesc : Tendsto (fun n => ht (f n)) atTop atTop := by
    have htend := (northcott_iff_tendsto ht).mp (inferInstance : Northcott ht)
    have h := htend.comp hinj.tendsto_cofinite
    rw [Nat.cofinite_eq_atTop] at h
    exact h
  have hsurj : Function.Surjective f := by
    intro x
    by_contra hn
    have hmiss (m : ℕ) : x ∉ seen m := by
      induction m with
      | zero => exact Finset.notMem_empty _
      | succ k ih =>
        rw [step, Finset.mem_insert]
        exact fun h => h.elim (fun h => hn ⟨k,h.symm⟩) ih
    obtain ⟨n,hn'⟩ := (hesc.eventually (eventually_gt_atTop (ht x))).exists
    exact hn'.not_ge (hmin (seen n) x (hmiss n))
  refine ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩, ?_, hesc⟩
  change Monotone (fun n => ht (f n))
  intro n m hnm
  have hsub : seen n ⊆ seen m := grow hnm
  exact hmin (seen n) (f m) (fun hm => fresh m (hsub hm))

/-- Reindex the actual upper divisor, discharging all fields of the r6
spectrum and its paired expansion with no change of the product. -/
theorem realize (hi : Infinite Occ) (hs : Summable (fun i : Occ => (‖w i‖ ^ 2)⁻¹))
    (hp : ∀ z : ℂ, xi (half + z) = xi half * pairedFactors w z) :
    ∃ D : Spectrum, D.XiExpansion := by
  obtain ⟨e, hmono, hesc⟩ := ordered hi
  let g : ℕ → ℝ := fun n => (w (e n)).im
  let δ : ℕ → ℝ := fun n => (w (e n)).re
  have hδ (n : ℕ) : |δ n| ≤ 1 / 2 := w_strip (e n)
  have hs' : Summable (fun n : ℕ => (‖w (e n)‖ ^ 2)⁻¹) :=
    (e.summable_iff (f := fun i : Occ => (‖w i‖ ^ 2)⁻¹)).mpr hs
  have hns : Summable (fun n => ((g n)^2 + (δ n)^2)⁻¹) := by
    have hw (n : ℕ) : (g n)^2 + (δ n)^2 = ‖w (e n)‖^2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [g, δ, pow_two, add_comm]
    simpa only [hw] using hs'
  let D : Spectrum :=
    ⟨g, δ, fun n => w_im (e n), hmono, hesc, hδ, ordinate_summable hδ hesc hns⟩
  have hD : D.w = w ∘ e := by
    funext n
    exact Complex.re_add_im (w (e n))
  refine ⟨D, 0, xi half, ?_⟩
  rw [hD]
  refine ⟨xi_half_ne, ?_, fun n => w_ne (e n), ?_, hs', 0, ?_⟩
  · rw [analyticOrderNatAt, (xi_analytic half (mem_univ _)).analyticOrderAt_eq_zero.mpr xi_half_ne,
      ENat.toNat_zero, mul_zero]
  · intro z hz
    let S := {i : Occ | w i = z ∨ w i = -z}
    have hf := fiber z hz
    have hmem : S ⊆ range e := fun i _ => e.surjective i
    change (e ⁻¹' S).Finite ∧ (e ⁻¹' S).ncard = analyticOrderNatAt xi (half + z)
    exact ⟨hf.1.preimage e.injective.injOn,
      (ncard_preimage_of_injective_subset_range e.injective hmem).trans hf.2⟩
  · intro z
    have he : pairedFactors (w ∘ e) z = pairedFactors w z :=
      e.tprod_eq (fun i : Occ => 1 - z^2 / (w i)^2)
    simpa only [he, mul_zero, pow_zero, mul_one, zero_mul, Complex.exp_zero] using hp z

end RiemannWetzel.XiZeros
end
