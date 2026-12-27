import FRONTIER10C.DifferentialMeasure
import FRONTIER10C.DMJetCover

/-!
Common finite nets for every algebraic specialization of the differential field.
Each successor stage adjoins one seed set, sums, bounded products and inverses
away from zero. The same depth parameter works for both inputs to each operation.
-/

namespace FRONTIER10C.DTA
noncomputable section
open Filter
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace CoverStage

/-- At every large depth the number of cells is at most exponential in the
depth. Their precision may be requested with an arbitrary exponential exponent
and an arbitrary fixed multiplicative loss. -/
def Narrow (s : Set ℝ) : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ ∀ (A : ℕ) (L B : ℝ), 0 < A → 1 ≤ L → 1 ≤ B →
    ∀ᶠ d : ℕ in atTop, ∃ (m : ℕ) (u : Fin m → ℝ), m ≤ M ^ d ∧
      ∀ x ∈ s, ∃ i, B * L ^ (A ^ d) * |x - u i| ≤ 1

theorem narrow_singleton (a : ℝ) : Narrow {a} := by
  refine ⟨1, le_rfl, ?_⟩
  intro A L B hA hL hB
  apply Eventually.of_forall
  intro d
  refine ⟨1, fun _ => a, by simp, ?_⟩
  intro x hx
  obtain rfl : x = a := hx
  exact ⟨0, by simp⟩

theorem narrow_jet (t : Point) (j : ℕ) :
    Narrow (Set.range (fun w : Path => value t.val (w,j))) := by
  refine ⟨2, by decide, ?_⟩
  intro A L B hA hL hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hBL : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
  filter_upwards [jet_net t j A (B * L) hBL] with d hd
  obtain ⟨u, hu⟩ := hd
  refine ⟨2 ^ d, u, le_rfl, ?_⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨i, hi⟩ := hu w
  refine ⟨i, le_trans ?_ hi⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hB (pow_pos hA d).ne')
      (pow_nonneg hL0 _)) (abs_nonneg _)

theorem Narrow.union {s t : Set ℝ} (hs : Narrow s) (ht : Narrow t) :
    Narrow (s ∪ t) := by
  obtain ⟨M, hM, h⟩ := hs
  obtain ⟨N, hN, k⟩ := ht
  refine ⟨2 * max M N, by omega, ?_⟩
  intro A L B hA hL hB
  filter_upwards [eventually_ge_atTop (1 : ℕ), h A L B hA hL hB,
    k A L B hA hL hB] with d hd hu hv
  obtain ⟨m, u, hm, hu⟩ := hu
  obtain ⟨n, v, hn, hv⟩ := hv
  let e : (Fin m ⊕ Fin n) ≃ Fin (m + n) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨m + n, fun i => Sum.elim u v (e.symm i), ?_, ?_⟩
  · have hm' := hm.trans (Nat.pow_le_pow_left (le_max_left M N) d)
    have hn' := hn.trans (Nat.pow_le_pow_left (le_max_right M N) d)
    rw [mul_pow]
    calc
      _ ≤ 2 * max M N ^ d := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) (by omega))
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := hu x hx
      exact ⟨e (.inl i), by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hv x hx
      exact ⟨e (.inr i), by simpa using hi⟩

/-- The restriction P belongs to the domain. In particular P need not hold
for the centres provided by the input nets. -/
def paired (s t : Set ℝ) (P : ℝ → ℝ → Prop) (f : ℝ → ℝ → ℝ) : Set ℝ :=
  {z | ∃ x ∈ s, ∃ y ∈ t, P x y ∧ f x y = z}

private theorem cell_bound {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    {x y a b' u v z : ℝ}
    (hx : 4 * c * b * |x - u| ≤ 1) (ha : 4 * c * b * |a - u| ≤ 1)
    (hy : 4 * c * b * |y - v| ≤ 1) (hb' : 4 * c * b * |b' - v| ≤ 1)
    (hz : z ≤ c * (|x - a| + |y - b'|)) :
    b * z ≤ 1 := by
  have h₁ := abs_sub_le x u a
  have h₂ := abs_sub_le y v b'
  rw [abs_sub_comm u a] at h₁
  rw [abs_sub_comm v b'] at h₂
  apply (mul_le_mul_of_nonneg_left (hz.trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc)) hb).trans
  have hsum := add_le_add (add_le_add hx ha) (add_le_add hy hb')
  calc
    _ = (4 * c * b * |x - u| + 4 * c * b * |a - u| +
          (4 * c * b * |y - v| + 4 * c * b * |b' - v|)) / 4 := by ring
    _ ≤ _ := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]; exact hsum.trans (by norm_num)

/-- Use one actual admissible output per occupied product cell. Inversion
therefore never requires inverting a truncated approximation to a denominator. -/
theorem Narrow.paired_image {s t : Set ℝ} (hs : Narrow s) (ht : Narrow t)
    (P : ℝ → ℝ → Prop) (f : ℝ → ℝ → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (lip : ∀ x y a b : ℝ, P x y → P a b →
      |f x y - f a b| ≤ c * (|x - a| + |y - b|)) :
    Narrow (paired s t P f) := by
  classical
  obtain ⟨M, hM, h⟩ := hs
  obtain ⟨N, hN, k⟩ := ht
  refine ⟨M * N, Nat.mul_pos hM hN, ?_⟩
  intro A L B hA hL hB
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hp : 1 ≤ 4 * c * B :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hB
  filter_upwards [h A L (4 * c * B) hA hL hp, k A L (4 * c * B) hA hL hp]
    with d hu hv
  obtain ⟨m, u, hm, hu⟩ := hu
  obtain ⟨n, v, hn, hv⟩ := hv
  let b := B * L ^ (A ^ d)
  have hb : 0 ≤ b := mul_nonneg hB0 (pow_nonneg hL0 _)
  let cell (p : Fin m × Fin n) (x y : ℝ) : Prop :=
    x ∈ s ∧ y ∈ t ∧ P x y ∧
      4 * c * b * |x - u p.1| ≤ 1 ∧ 4 * c * b * |y - v p.2| ≤ 1
  have pick (p : Fin m × Fin n) :
      ∃ z : ℝ, ∀ x y, cell p x y → b * |f x y - z| ≤ 1 := by
    by_cases hocc : ∃ x y, cell p x y
    · obtain ⟨a, a', _, _, ha, ha₁, ha₂⟩ := hocc
      refine ⟨f a a', ?_⟩
      rintro x y ⟨_, _, hxy, hx, hy⟩
      exact cell_bound hb hc0 hx ha₁ hy ha₂ (lip x y a a' hxy ha)
    · exact ⟨0, fun x y hxy => (hocc ⟨x, y, hxy⟩).elim⟩
  choose z hz using pick
  let e : (Fin m × Fin n) ≃ Fin (m * n) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨m * n, fun i => z (e.symm i), by rw [mul_pow]; exact Nat.mul_le_mul hm hn, ?_⟩
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  obtain ⟨i, hi⟩ := hu x hx
  obtain ⟨j, hj⟩ := hv y hy
  rw [mul_assoc (4 * c) B] at hi hj
  refine ⟨e (i,j), ?_⟩
  dsimp only
  rw [e.symm_apply_apply]
  exact hz (i,j) x y ⟨hx, hy, hxy, hi, hj⟩

def sums (s : Set ℝ) : Set ℝ :=
  paired s s (fun _ _ => True) (· + ·)

def products (n : ℕ) (s : Set ℝ) : Set ℝ :=
  paired s s (fun x y => |x| ≤ (n : ℝ) ∧ |y| ≤ (n : ℝ)) (· * ·)

def reciprocals (n : ℕ) (s : Set ℝ) : Set ℝ :=
  paired s s (fun x _ => x ≠ 0 ∧ |x⁻¹| ≤ (n : ℝ)) (fun x _ => x⁻¹)

theorem Narrow.adds {s : Set ℝ} (hs : Narrow s) : Narrow (sums s) := by
  unfold sums
  refine hs.paired_image hs _ _ 1 le_rfl ?_
  intro x y a b _ _
  change |x + y - (a + b)| ≤ 1 * (|x - a| + |y - b|)
  rw [one_mul, show x + y - (a + b) = (x - a) + (y - b) by ring]
  exact abs_add_le _ _

theorem Narrow.muls {s : Set ℝ} (hs : Narrow s) (n : ℕ) :
    Narrow (products n s) := by
  unfold products
  refine hs.paired_image hs _ _ ((n : ℝ) + 1) (by simp) ?_
  rintro x y a b ⟨_, hy⟩ ⟨ha, _⟩
  change |x * y - a * b| ≤ ((n : ℝ) + 1) * (|x - a| + |y - b|)
  calc
    _ = |(x - a) * y + a * (y - b)| := by congr 1; ring
    _ ≤ |(x - a) * y| + |a * (y - b)| := abs_add_le _ _
    _ ≤ |x - a| * (n : ℝ) + (n : ℝ) * |y - b| := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ = (n : ℝ) * (|x - a| + |y - b|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem Narrow.invs {s : Set ℝ} (hs : Narrow s) (n : ℕ) :
    Narrow (reciprocals n s) := by
  have hp : 1 ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by simp)
  unfold reciprocals
  refine hs.paired_image hs _ _ _ hp ?_
  rintro x y a b ⟨hx, hx'⟩ ⟨ha, ha'⟩
  change |x⁻¹ - a⁻¹| ≤ ((n : ℝ) + 1) ^ 2 * (|x - a| + |y - b|)
  have ht : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  calc
    _ = |(a - x) * x⁻¹ * a⁻¹| := by congr 1; field_simp <;> ring
    _ = |a - x| * |x⁻¹| * |a⁻¹| := by rw [abs_mul, abs_mul]
    _ ≤ |a - x| * ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hx'.trans ht) (abs_nonneg _))
        (ha'.trans ht) (abs_nonneg _) (by positivity)
    _ = ((n : ℝ) + 1) ^ 2 * |x - a| := by rw [abs_sub_comm a x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)

/-- Countability uses the root sets of rational polynomials. Both Point and
Input are instances with a different upper endpoint. -/
theorem countable_interval (a : ℝ) :
    Countable {t : ℝ // 0 < t ∧ t < a ∧ IsAlgebraic ℚ t} := by
  letI : Countable (Polynomial ℚ) := by
    let enc : Polynomial ℚ → (ℕ →₀ ℚ) := fun p =>
      ⟨p.support, p.coeff, fun _ => Polynomial.mem_support_iff⟩
    have hinj : Function.Injective enc := by
      intro p q hpq
      apply Polynomial.ext
      intro n
      exact DFunLike.congr_fun hpq n
    exact hinj.countable
  have hc : (⋃ p : Polynomial ℚ, p.rootSet ℝ).Countable :=
    Set.countable_iUnion fun p => (p.rootSet_finite ℝ).countable
  have hs : {t : ℝ | 0 < t ∧ t < a ∧ IsAlgebraic ℚ t}.Countable := by
    refine hc.mono ?_
    rintro x ⟨_, _, p, hp, hx⟩
    exact Set.mem_iUnion.mpr ⟨p, Polynomial.mem_rootSet.mpr ⟨hp, hx⟩⟩
  exact hs.to_subtype

theorem countable_point : Countable Point := countable_interval 1
theorem countable_input : Countable Input := countable_interval 2

abbrev Seed := ℚ ⊕ (Point × ℕ)

def initial : Seed → Set ℝ
  | .inl q => {(q : ℝ)}
  | .inr (t,j) => Set.range (fun w : Path => value t.val (w,j))

theorem narrow_initial (i : Seed) : Narrow (initial i) := by
  rcases i with q | ⟨t,j⟩
  · exact narrow_singleton _
  · exact narrow_jet t j

def stages (e : ℕ → Seed) : ℕ → Set ℝ
  | 0 => {0}
  | n + 1 =>
    let s := stages e n
    s ∪ (initial (e n) ∪ (sums s ∪ (products n s ∪ reciprocals n s)))

theorem stage_mono (e : ℕ → Seed) : Monotone (stages e) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  rw [stages]
  exact Or.inl hx

theorem narrow_stage (e : ℕ → Seed) (n : ℕ) : Narrow (stages e n) := by
  induction n with
  | zero => exact narrow_singleton 0
  | succ n ih =>
    rw [stages]
    exact ih.union ((narrow_initial _).union (ih.adds.union ((ih.muls n).union (ih.invs n))))

theorem stage_fine (e : ℕ → Seed) : FineCovers (stages e) := by
  intro n B L hB hL
  obtain ⟨M, hM, h⟩ := narrow_stage e n
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B from hB)
  have hl0 := zero_lt_one.trans_le hl
  have hb0 := zero_lt_one.trans_le hb
  obtain ⟨d, m, u, hm, hu⟩ :=
    (h M L ((B : ℝ) * L) hM hl (one_le_mul_of_one_le_of_one_le hb hl)).exists
  refine ⟨m, u, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := hu x hx
  refine ⟨i, (le_div_iff₀ hl0).mpr ?_⟩
  calc
    _ = (B : ℝ) * L * (L : ℝ) ^ m * |x - u i| := by ring
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hm) (mul_nonneg hb0.le hl0.le))
      (abs_nonneg _)) hi

/-- All operations use stages which can be enlarged after the inputs are fixed. -/
abbrev carrier (e : ℕ → Seed) : Set ℝ := ⋃ n, stages e n

variable {e : ℕ → Seed}

theorem mem_initial (he : Function.Surjective e) (i : Seed)
    {x : ℝ} (hx : x ∈ initial i) : x ∈ carrier e := by
  obtain ⟨n, rfl⟩ := he i
  apply Set.mem_iUnion.mpr
  refine ⟨n+1, ?_⟩
  rw [stages]
  exact Or.inr (Or.inl hx)

theorem mem_sum {x y : ℝ} (hx : x ∈ carrier e) (hy : y ∈ carrier e) :
    x + y ∈ carrier e := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  apply Set.mem_iUnion.mpr
  refine ⟨max i j + 1, ?_⟩
  rw [stages]
  exact Or.inr (Or.inr (Or.inl
    ⟨x, stage_mono e (le_max_left i j) hi, y, stage_mono e (le_max_right i j) hj,
      trivial, rfl⟩))

theorem mem_product {x y : ℝ} (hx : x ∈ carrier e) (hy : y ∈ carrier e) :
    x * y ∈ carrier e := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  obtain ⟨k, hk⟩ := exists_nat_gt (max |x| |y|)
  let n := max (max i j) k
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right (max i j) k)
  have hn := hk.le.trans hkn
  have hxn : x ∈ stages e n := stage_mono e ((le_max_left i j).trans (le_max_left _ k)) hi
  have hyn : y ∈ stages e n := stage_mono e ((le_max_right i j).trans (le_max_left _ k)) hj
  apply Set.mem_iUnion.mpr
  refine ⟨n+1, ?_⟩
  rw [stages]
  exact Or.inr (Or.inr (Or.inr (Or.inl
    ⟨x, hxn, y, hyn, max_le_iff.mp hn, rfl⟩)))

theorem mem_inverse {x : ℝ} (hx : x ∈ carrier e) (hne : x ≠ 0) :
    x⁻¹ ∈ carrier e := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨k, hk⟩ := exists_nat_gt |x⁻¹|
  let n := max i k
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right i k)
  have hxn : x ∈ stages e n := stage_mono e (le_max_left i k) hi
  apply Set.mem_iUnion.mpr
  refine ⟨n+1, ?_⟩
  rw [stages]
  exact Or.inr (Or.inr (Or.inr (Or.inr
    ⟨x, hxn, x, hxn, ⟨hne, hk.le.trans hkn⟩, rfl⟩)))

theorem mem_jet (he : Function.Surjective e) (t : Point) (j : ℕ) (w : Path) :
    value t.val (w,j) ∈ carrier e :=
  mem_initial he (.inr (t,j)) ⟨w, rfl⟩

theorem mem_rat (he : Function.Surjective e) (q : ℚ) : (q : ℝ) ∈ carrier e :=
  mem_initial he (.inl q) rfl

theorem mem_raw (he : Function.Surjective e) (t : Input) (i : Label) :
    raw t.val i ∈ carrier e := by
  have h₁ := mem_jet he (arg t i.1.1) i.2 i.1.2.val
  have h₂ := mem_jet he (arg t i.1.1) i.2 origin
  have hneg : (-1 : ℝ) ∈ carrier e := by simpa using mem_rat he (-1)
  change value (arg t i.1.1).val (i.1.2.val, i.2) -
    value (arg t i.1.1).val (origin, i.2) ∈ carrier e
  rw [sub_eq_add_neg, ← neg_one_mul]
  exact mem_sum h₁ (mem_product hneg h₂)

theorem stage_range (he : Function.Surjective e) (t : Input) :
    Set.range (ev t) ⊆ ⋃ n, stages e n := by
  rintro _ ⟨a, rfl⟩
  refine field_induction (motive := fun z => ev t z ∈ carrier e) a ?_ ?_ ?_ ?_ ?_
  · intro q
    rw [map_ratCast]
    exact mem_rat he q
  · intro i
    rw [ev_gen]
    exact mem_raw he t i
  · intro x y hx hy
    rw [map_add]
    exact mem_sum hx hy
  · intro x y hx hy
    rw [map_mul]
    exact mem_product hx hy
  · intro x y hy hx hy'
    rw [map_div₀, div_eq_mul_inv]
    have hn : ev t y ≠ 0 := fun h =>
      hy (ev_injective t (h.trans (map_zero (ev t)).symm))
    exact mem_product hx (mem_inverse hy' hn)

end CoverStage

/-- The same increasing sequence of stages works at every algebraic input.
Only point and order labels are enumerated. Each jet seed covers all paths. -/
theorem field_covers : FieldCovers := by
  letI : Countable Point := CoverStage.countable_point
  letI : Nonempty CoverStage.Seed := ⟨.inl 0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat CoverStage.Seed
  exact ⟨CoverStage.stages e, CoverStage.stage_fine e, CoverStage.stage_mono e,
    CoverStage.stage_range he⟩

end
end FRONTIER10C.DTA
