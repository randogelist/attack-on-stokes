import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Counting

/-! The discarded powers are controlled by finite splitting of rational primes.
No prime number theorem or bounds for Hecke traces enter this estimate. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement.Places
open Filter
open scoped Topology Classical
variable {V : Type*}

def PowerBound (R : Places V) : Prop :=
  ∃ K : ℝ, ∀ᶠ Y : ℝ in atTop,
    (∑ i ∈ R.cut Y, if R.keep true i then 0 else R.weight i) ≤
      K * Real.sqrt Y * Real.log Y

variable {R : Places V}

theorem PowerBound.tail (h : R.PowerBound) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (R.discarded a b) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := h
  have hb : 0 < b := ha.trans_lt hab
  have ht : 0 < b - a := sub_pos.mpr hab
  have htop : Tendsto (fun X : ℝ => b * X) atTop atTop :=
    tendsto_id.const_mul_atTop hb
  have hlog : Tendsto (fun Y : ℝ => Real.log Y / Real.sqrt Y) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (show 0 < (1/2 : ℝ) by norm_num)).tendsto_div_nhds_zero
  have hu : Tendsto (fun X : ℝ =>
      (K*b/(b-a)) * (Real.log (b*X) / Real.sqrt (b*X))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hlog.comp htop).const_mul (K*b/(b-a))
  have hn (i : V × ℕ) : 0 ≤ (if R.keep true i then 0 else R.weight i) := by
    split
    · exact le_rfl
    · exact R.weight_nonneg i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hx
    unfold discarded
    exact div_nonneg (Finset.sum_nonneg fun i _ => hn i) (mul_pos ht hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ), htop.eventually hK] with X hx hY
    have hbx := mul_pos hb hx
    have hs := Real.sqrt_pos.mpr hbx
    have sub : R.band a b X ⊆ R.cut (b*X) :=
      fun _ hi => (Finset.mem_sdiff.mp hi).1
    unfold discarded
    calc
      _ ≤ K * Real.sqrt (b*X) * Real.log (b*X) / ((b-a)*X) :=
        div_le_div_of_nonneg_right
          ((Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hn i)).trans hY)
          (mul_pos ht hx).le
      _ = _ := by
        rw [div_mul_div_comm]
        apply (div_eq_div_iff (mul_pos ht hx).ne' (mul_pos ht hs).ne').mpr
        calc
          _ = K * Real.log (b*X) * (b-a) * Real.sqrt (b*X)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hbx.le]; ring

/-- A prime below each retained place and at most d places above any prime.
Slots distinguish different places even when their residue degrees agree. -/
structure Splitting (R : Places V) (d : ℕ) where
  p : V → ℕ
  prime : ∀ v, (p v).Prime
  degree : V → ℕ
  pos : ∀ v, 0 < degree v
  norm_eq : ∀ v, R.q v = p v ^ degree v
  slot : V → Fin d
  inj : Function.Injective (fun v => (p v, slot v))

variable {d : ℕ}

private theorem Splitting.small_prime (S : R.Splitting d) {Y : ℝ} (hY : 1 ≤ Y)
    {i : V × ℕ} (hi : i ∈ R.cut Y) (hk : ¬ R.keep true i) :
    (S.p i.1 : ℝ) ≤ Real.sqrt Y := by
  have he : 2 ≤ S.degree i.1 * (i.2 + 1) := by
    by_cases hz : i.2 = 0
    · have hne : S.degree i.1 ≠ 1 := by
        intro heq
        apply hk
        refine ⟨hz, fun _ => ?_⟩
        rw [S.norm_eq, heq, pow_one]
        exact S.prime i.1
      rw [hz, zero_add, mul_one]
      have := S.pos i.1
      omega
    · calc
        2 ≤ i.2 + 1 := by omega
        _ = 1 * (i.2 + 1) := (one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (S.pos i.1)
  have hp : (1 : ℝ) ≤ S.p i.1 := by exact_mod_cast (S.prime i.1).one_le
  apply (Real.le_sqrt (zero_le_one.trans hp) (zero_le_one.trans hY)).mpr
  apply (pow_le_pow_right₀ hp he).trans
  rw [pow_mul]
  simpa only [S.norm_eq, Nat.cast_pow] using (R.mem i Y).mp hi

/-- For a fixed place, the log weights of all powers in the cut sum to at most log Y. -/
private theorem fiber_bound {Y : ℝ} (hY : 1 ≤ Y) (s : Finset (V × ℕ))
    (hs : s ⊆ R.cut Y) (v : V) :
    (∑ i ∈ s with i.1 = v, R.weight i) ≤ Real.log Y := by
  let t := s.filter (fun i => i.1 = v)
  have hq : (1 : ℝ) < R.q v := by
    exact_mod_cast (show 1 < R.q v from R.two v)
  have hl := Real.log_pos hq
  have hz := div_nonneg (Real.log_nonneg hY) hl.le
  have hc : t.card ≤ (Finset.range ⌊Real.log Y / Real.log (R.q v : ℝ)⌋₊).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro i hi
      obtain ⟨his,hiv⟩ := Finset.mem_filter.mp (show i ∈ t from hi)
      have hpow := (R.mem i Y).mp (hs his)
      rw [hiv] at hpow
      have h := Real.log_le_log (pow_pos (zero_lt_one.trans hq) _) hpow
      rw [Real.log_pow] at h
      apply Finset.mem_range.mpr
      change i.2 + 1 ≤ ⌊Real.log Y / Real.log (R.q v : ℝ)⌋₊
      exact (Nat.le_floor_iff hz).mpr ((le_div_iff₀ hl).mpr h)
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp (show i ∈ t from hi)).2
      have hj' := (Finset.mem_filter.mp (show j ∈ t from hj)).2
      exact Prod.ext (hi'.trans hj'.symm) hij
  rw [Finset.card_range] at hc
  calc
    _ = ∑ _i ∈ t, Real.log (R.q v : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [weight, (Finset.mem_filter.mp hi).2]
    _ = (t.card : ℝ) * Real.log (R.q v : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (le_div_iff₀ hl).mp ((Nat.le_floor_iff hz).mp hc)

theorem Splitting.powerBound (S : R.Splitting d) : R.PowerBound := by
  refine ⟨d, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  let s := (R.cut Y).filter (fun i => ¬ R.keep true i)
  let u := s.image Prod.fst
  have hc : u.card ≤ ((Finset.Ioc 0 ⌊Real.sqrt Y⌋₊) ×ˢ (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_le_card_of_injOn (fun v => (S.p v, S.slot v)) ?_ S.inj.injOn
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show v ∈ u from hv)
    obtain ⟨hi',hk⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨(S.prime i.1).pos,
      (Nat.le_floor_iff (Real.sqrt_nonneg Y)).mpr (S.small_prime hY hi' hk)⟩,
      Finset.mem_univ _⟩
  simp only [Finset.card_product, Nat.card_Ioc, Nat.sub_zero, Finset.card_univ,
    Fintype.card_fin] at hc
  have hc' : (u.card : ℝ) ≤ d * Real.sqrt Y := by
    rw [mul_comm]
    exact (show (u.card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ) * d by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg Y)) (Nat.cast_nonneg d))
  have hm : ∀ i ∈ s, i.1 ∈ u := fun i hi => Finset.mem_image_of_mem Prod.fst hi
  calc
    _ = ∑ i ∈ s, R.weight i := by
      unfold s
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hk : R.keep true i <;> simp [hk]
    _ = ∑ v ∈ u, ∑ i ∈ s with i.1 = v, R.weight i :=
      (Finset.sum_fiberwise_of_maps_to (g := Prod.fst) hm R.weight).symm
    _ ≤ ∑ _v ∈ u, Real.log Y :=
      Finset.sum_le_sum fun v _ => fiber_bound (R := R) hY s (Finset.filter_subset _ _) v
    _ = (u.card : ℝ) * Real.log Y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' (Real.log_nonneg hY)

end GL2Improvement.Places
end
