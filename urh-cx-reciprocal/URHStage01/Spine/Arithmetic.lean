import URHConditional.Spine.Registry
import URHConditional.Spine.S01.Spine.Stability
import URHConditional.Spine.S01.Spine.Descent
import Mathlib

/-! The integer floors of the frozen registry satisfy the rational
size and coherence conditions for every linearly bounded real row. -/

set_option autoImplicit false
namespace URHConditional.StageOne
open Registry S01Core

/-- Euclidean rounding is one-sided, including for negative coefficients. -/
theorem digit_interval (x : Row) (m r : ℕ) (hm : 0 < m) :
    (digitQ x.code m r : ℝ) ≤ x.coeff r ∧
      x.coeff r ≤ (digitQ x.code m r : ℝ) + (err m : ℝ) := by
  have hp : (0 : ℝ) < (m : ℝ)^4 := by positivity
  let t := (m : ℝ)^4 * x.coeff r
  unfold digitQ err
  push_cast
  change (⌊t⌋ : ℝ) / (m : ℝ)^4 ≤ x.coeff r ∧
    x.coeff r ≤ (⌊t⌋ : ℝ) / (m : ℝ)^4 + 1 / (m : ℝ)^4
  constructor
  · rw [div_le_iff₀ hp, mul_comm (x.coeff r)]
    exact Int.floor_le t
  · rw [← add_div, le_div_iff₀ hp, mul_comm (x.coeff r)]
    exact (Int.lt_floor_add_one t).le

/-- The two rounding inequalities suffice for all comparisons of
different sizes. The only coefficient input is the linear bound. -/
theorem controlled_row (x : Row) (hd : 0 < x.degree)
    (bound : ∀ r : ℕ, 2 ≤ r → |x.coeff r| ≤ (x.degree : ℝ) * (r : ℝ)) :
    Controlled x.code x.degree := by
  refine ⟨hd, ?_, ?_⟩
  · intro m r hr hrm
    have h := digit_interval x m r (by omega)
    have a := abs_le.mp (bound r hr)
    have e : (0 : ℝ) ≤ (err m : ℝ) := by unfold err; positivity
    have b : |(digitQ x.code m r : ℝ)| ≤
        (x.degree : ℝ) * (r : ℝ) + (err m : ℝ) := by
      exact abs_le.mpr ⟨by linarith only [h.2, a.1], by linarith only [h.1, a.2, e]⟩
    apply abs_le.mpr
    constructor
    · exact_mod_cast (abs_le.mp b).1
    · exact_mod_cast (abs_le.mp b).2
  · intro m n r hr hrm hmn
    have u := digit_interval x m r (by omega)
    have v := digit_interval x n r (by omega)
    have em : (0 : ℝ) ≤ (err m : ℝ) := by unfold err; positivity
    have en : (0 : ℝ) ≤ (err n : ℝ) := by unfold err; positivity
    have b : |(digitQ x.code m r : ℝ) - (digitQ x.code n r : ℝ)| ≤
        (err m : ℝ) + (err n : ℝ) := by
      exact abs_le.mpr ⟨by linarith only [u.2, v.1, en], by linarith only [u.1, v.2, em]⟩
    apply abs_le.mpr
    constructor
    · exact_mod_cast (abs_le.mp b).1
    · exact_mod_cast (abs_le.mp b).2

end URHConditional.StageOne

/-! Coefficient bounds for the literal degree-one rows at every prime power. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.StageOne

open Registry TheEndOfRH

private theorem mangoldt_bound (n : ℕ) (hn : 2 ≤ n) :
    ArithmeticFunction.vonMangoldt n ≤ (n : ℝ) := by
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
  exact le_trans ArithmeticFunction.vonMangoldt_le_log
    (le_trans (Real.log_le_sub_one_of_pos hnR) (sub_le_self _ zero_le_one))

theorem zeta_bound :
    1 ≤ zeta.degree ∧
      ∀ n : ℕ, 2 ≤ n → |zeta.coeff n| ≤ (zeta.degree : ℝ) * n := by
  refine ⟨le_rfl, ?_⟩
  intro n hn
  change |ArithmeticFunction.vonMangoldt n| ≤ ((1 : ℕ) : ℝ) * n
  rw [Nat.cast_one, one_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mangoldt_bound n hn

theorem dirichlet_bound (D : PrimitiveDirichletFactor) :
    1 ≤ (dirichlet D).degree ∧
      ∀ n : ℕ, 2 ≤ n → |(dirichlet D).coeff n| ≤ ((dirichlet D).degree : ℝ) * n := by
  let _ : NeZero D.modulus := D.nonzero
  refine ⟨le_rfl, ?_⟩
  intro n hn
  change |(D.character (n : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt n| ≤
    ((1 : ℕ) : ℝ) * n
  rw [Nat.cast_one, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hχ : |(D.character (n : ZMod D.modulus)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (D.character.norm_le_one _)
  exact mul_le_mul hχ (mangoldt_bound n hn) ArithmeticFunction.vonMangoldt_nonneg zero_le_one

end URHConditional.StageOne
end

/-! Uniform entrywise signs, independent of any zero statement. -/
set_option autoImplicit false
namespace URHConditional.StageOne
open Registry S01Core TheEndOfRH

def Size (x : Row) : Prop :=
  1 ≤ x.degree ∧ ∀ n : ℕ, 2 ≤ n → |x.coeff n| ≤ (x.degree : ℝ) * n

def Admissible (x : Row) : Prop := Size x ∧ x.degree ≤ x.bias

private theorem floor_quotient (a b : ℤ) (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) * b ≤ (a : ℝ) := by
  have he : a / b * b ≤ a := by
    rw [mul_comm]
    have h := Int.emod_add_mul_ediv a b
    have hu := Int.emod_nonneg a hb.ne'
    exact (le_add_of_nonneg_left hu).trans h.le
  exact_mod_cast he

private theorem upper_step (x : Row) (hs : Size x) (m i k : ℕ) (hk : 1 ≤ k) :
    ((x.code.digit m (k+1) / ((k+1 : ℕ) : ℤ)^(6+i) : ℤ) : ℝ) ≤
      ((m : ℝ)^4 * x.degree) * (1 / (k : ℝ) - 1 / ((k : ℝ)+1)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have h := floor_quotient (x.code.digit m (k+1))
    (((k+1 : ℕ) : ℤ)^(6+i)) (by positivity)
  have he : ((((k+1 : ℕ) : ℤ)^(6+i) : ℤ) : ℝ) =
      ((k : ℝ)+1)^(6+i) := by simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  rw [he] at h
  have ha := (abs_le.mp (hs.2 (k+1) (by omega))).2
  rw [Nat.cast_add, Nat.cast_one] at ha
  have hu : (x.code.digit m (k+1) : ℝ) ≤
      ((m : ℝ)^4 * x.degree) * ((k : ℝ)+1) := by
    rw [mul_assoc]
    exact (Int.floor_le ((m : ℝ)^4 * x.coeff (k+1))).trans
      (mul_le_mul_of_nonneg_left ha (by positivity))
  have pw : ((k : ℝ)+1)^3 ≤ ((k : ℝ)+1)^(6+i) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  calc
    _ ≤ ((m : ℝ)^4 * x.degree) * ((k : ℝ)+1) / ((k : ℝ)+1)^(6+i) :=
      (le_div_iff₀ (by positivity)).mpr (h.trans hu)
    _ ≤ ((m : ℝ)^4 * x.degree) * ((k : ℝ)+1) / ((k : ℝ)+1)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) pw
    _ = ((m : ℝ)^4 * x.degree) * (1 / ((k : ℝ)+1)^2) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp; linarith

private theorem upper_sum (x : Row) (hs : Size x) (m i : ℕ) :
    (∑ r ∈ Finset.Icc 2 m, x.code.digit m r / (r : ℤ)^(6+i)) ≤
      (m : ℤ)^4 * x.degree := by
  let f (r : ℕ) := x.code.digit m r / (r : ℤ)^(6+i)
  let A := (m : ℝ)^4 * x.degree
  have pos : 0 ≤ A := by dsimp [A]; positivity
  have step (k : ℕ) (hk : 1 ≤ k) :
      (∑ r ∈ Finset.Icc 2 k, (f r : ℝ)) ≤ A * (1 - 1 / (k : ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have he : Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
        ext t
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [he, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]
      refine (add_le_add (upper_step x hs m i k hk) ih).trans ?_
      dsimp only [A]
      exact le_of_eq (by ring)
  by_cases hm : 1 ≤ m
  · have hh : (∑ r ∈ Finset.Icc 2 m, (f r : ℝ)) ≤ (m : ℝ)^4 * x.degree :=
      (step m hm).trans (mul_le_of_le_one_right pos (sub_le_self _ (by positivity)))
    change (∑ r ∈ Finset.Icc 2 m, f r) ≤ (m : ℤ)^4 * x.degree
    exact_mod_cast hh
  · have hz : m = 0 := by omega
    simp [hz]

theorem word_nonnegative (x : Row) (hx : Admissible x) (m i : ℕ) :
    0 ≤ word x.code m i := by
  have hh : 1 ≤ harmonic (6+i) := by
    have one : 1 ∈ Finset.Icc 1 (6+i) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h := Finset.single_le_sum (f := fun r : ℕ => 1 / (r : ℚ))
      (fun r _ => by positivity) one
    simpa only [harmonic, Nat.cast_one, div_one] using h
  have hA : (m : ℤ)^4 * x.degree ≤ ⌊(m : ℚ)^4 * x.code.bias * harmonic (6+i)⌋ := by
    apply Int.le_floor.mpr
    push_cast
    have hdb : (x.degree : ℚ) ≤ x.code.bias := by exact_mod_cast hx.2
    exact le_trans (mul_le_mul_of_nonneg_left hdb (pow_nonneg (Nat.cast_nonneg m) 4))
      (le_mul_of_one_le_right (by positivity) hh)
  have hB : 0 ≤ ⌊(m : ℚ)^4 * x.code.pole / (5+(i : ℚ))⌋ :=
    Int.floor_nonneg.mpr (by positivity)
  unfold word
  exact sub_nonneg.mpr ((upper_sum x hx.1 m i).trans (hA.trans (le_add_of_nonneg_right hB)))

theorem grid_nonnegative (x : Row) (hx : Admissible x) (m i j : ℕ) :
    0 ≤ grid x.code m i j := by
  have s (k : ℕ) : 0 ≤ sample x.code m k :=
    div_nonneg (by exact_mod_cast word_nonnegative x hx m k) (by positivity)
  unfold grid
  apply add_nonneg (div_nonneg (add_nonneg (s i) (s j)) (by positivity))
  split <;> first | exact sq_nonneg _ | exact le_rfl

theorem zeta_admissible : Admissible zeta :=
  ⟨zeta_bound, by change 1 ≤ 60; decide⟩

theorem dirichlet_admissible (D : PrimitiveDirichletFactor) :
    Admissible (dirichlet D) := by
  refine ⟨dirichlet_bound D, ?_⟩
  change 1 ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
  omega

end URHConditional.StageOne

/-! Reduction to integer directions having both signs. -/
set_option autoImplicit false
namespace URHConditional.StageOne

open S01Core

def Mixed {d : ℕ} (v : Fin d → ℚ) : Prop :=
  (∃ i, 0 < v i) ∧ (∃ j, v j < 0)

theorem block_of_mixed (c : Code) (n d : ℕ)
    (hg : ∀ i j : ℕ, 0 ≤ grid c n i j)
    (hm : ∀ v : Fin d → ℚ, Mixed v → 0 ≤ block c n v)
    (v : Fin d → ℚ) : 0 ≤ block c n v := by
  by_cases hp : ∃ i, 0 < v i
  · by_cases hn : ∃ j, v j < 0
    · exact hm v ⟨hp, hn⟩
    · have h (j : Fin d) : 0 ≤ v j := le_of_not_gt (fun e => hn ⟨j, e⟩)
      unfold block
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (h i) (hg i.val j.val)) (h j)
  · have h (i : Fin d) : v i ≤ 0 := le_of_not_gt (fun e => hp ⟨i, e⟩)
    unfold block
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
        (h i) (hg i.val j.val)) (h j)

def IntegerMixed (c : Code) (n d : ℕ) : Prop :=
  ∀ z : Fin d → ℤ, Mixed (fun i => (z i : ℚ)) →
    0 ≤ block c n (fun i => (z i : ℚ))

private theorem clear_vector {d : ℕ} (v : Fin d → ℚ) :
    ∃ (a : ℚ) (z : Fin d → ℤ), 0 < a ∧ ∀ i, (z i : ℚ) = a * v i := by
  let N := ∏ i : Fin d, (v i).den
  have hp : 0 < N := Finset.prod_pos fun i _ => (v i).den_pos
  have hs (i : Fin d) : ∃ t : ℤ, (t : ℚ) = (N : ℚ) * v i := by
    have hd : (v i).den ∣ N :=
      Finset.dvd_prod_of_mem (fun j : Fin d => (v j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hd
    have hn : (0 : ℚ) < ((v i).den : ℚ) := by exact_mod_cast (v i).den_pos
    have he : ((v i).num : ℚ) = v i * ((v i).den : ℚ) :=
      (div_eq_iff hn.ne').mp (Rat.num_div_den (v i))
    refine ⟨(k : ℤ) * (v i).num, ?_⟩
    rw [hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, he]
    ring
  choose z hz using hs
  exact ⟨(N : ℚ), z, by exact_mod_cast hp, hz⟩

theorem block_of_integer_mixed (c : Code) (n d : ℕ)
    (hg : ∀ i j : ℕ, 0 ≤ grid c n i j)
    (hm : IntegerMixed c n d) (v : Fin d → ℚ) : 0 ≤ block c n v := by
  refine block_of_mixed c n d hg ?_ v
  intro u hu
  obtain ⟨a, z, ha, hz⟩ := clear_vector u
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hu
  have hmix : Mixed (fun l => (z l : ℚ)) := by
    refine ⟨⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · change 0 < (z i : ℚ)
      rw [hz i]
      exact mul_pos ha hi
    · change (z j : ℚ) < 0
      rw [hz j]
      exact mul_neg_of_pos_of_neg ha hj
  have he : block c n (fun l => (z l : ℚ)) = a^2 * block c n u := by
    unfold block
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (z r : ℚ) * grid c n r.val s.val * (z s : ℚ) = _
    rw [hz r, hz s]
    ring
  have h := hm z hmix
  rw [he] at h
  by_contra! e
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg (pow_pos ha 2) e)

theorem integer_mixed_iff (c : Code) (n d : ℕ)
    (hg : ∀ i j : ℕ, 0 ≤ grid c n i j) :
    IntegerMixed c n d ↔ ∀ v : Fin d → ℚ, 0 ≤ block c n v :=
  ⟨block_of_integer_mixed c n d hg, fun h z _ => h (fun i => (z i : ℚ))⟩

end URHConditional.StageOne

/-! Transfer the exact certificates to a test on smaller integer vectors. -/
set_option autoImplicit false
namespace URHConditional.StageOne
open Registry S01Core TheEndOfRH

/-- Only use the leading m by m block of the grid at size 2m. -/
def Test (x : Row) : Prop :=
  ∀ m : ℕ, x.cutoff ≤ m → IntegerMixed x.code (2*m) m

theorem descend (x : Row) (hs : Size x) (m n : ℕ)
    (hm : x.cutoff ≤ m) (hn : 2*m ≤ n)
    (h : ∀ v : Fin m → ℚ, 0 ≤ block x.code n v) : Pass x.code m := by
  have hh : 2 ≤ m := (max_le_iff.mp hm).1
  have hd : x.degree ≤ m := (max_le_iff.mp hm).2
  have hc := controlled_row x hs.1 hs.2
  refine (pass_iff_strict _ _).mpr ⟨by omega, ?_⟩
  intro v hv
  apply signed_descent x.code m n hh hn (stable_samples_twice hc m n hh hd hn) v hv
  exact add_nonneg (h v) (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => sq_nonneg _))

theorem row_descent (x : Row) (hs : Size x) (h : Cofinal x) :
    ∀ m, x.cutoff ≤ m → Pass x.code m := by
  intro m hm
  obtain ⟨n, hn, p⟩ := h (2*m)
  exact descend x hs m n hm hn (block_nonneg p (by omega : m ≤ n))

theorem test_to_pass (x : Row) (hx : Admissible x) (h : Test x) (m : ℕ)
    (hm : x.cutoff ≤ m) : Pass x.code m :=
  descend x hx.1 m (2*m) hm le_rfl
    (block_of_integer_mixed x.code (2*m) m (grid_nonnegative x hx (2*m)) (h m hm))

theorem test_of_all (x : Row) (h : ∀ m, x.cutoff ≤ m → Pass x.code m) :
    Test x := by
  intro m hm z _
  exact block_nonneg (h (2*m) (by omega)) (by omega : m ≤ 2*m) (fun i => (z i : ℚ))

theorem cofinal_iff_test (x : Row) (hx : Admissible x) : Cofinal x ↔ Test x := by
  constructor
  · intro h
    exact test_of_all x (row_descent x hx.1 h)
  · intro h M
    exact ⟨max M x.cutoff, le_max_left _ _, test_to_pass x hx h _ (le_max_right _ _)⟩

theorem zeta_iff_test : Cofinal zeta ↔ Test zeta :=
  cofinal_iff_test zeta zeta_admissible

theorem dirichlet_iff_test (D : PrimitiveDirichletFactor) :
    Cofinal (dirichlet D) ↔ Test (dirichlet D) :=
  cofinal_iff_test _ (dirichlet_admissible D)

/-- Failure at one eligible size is permanent after 2m. -/
theorem excludes_late (x : Row) (hx : Size x) (m : ℕ) (hm : x.cutoff ≤ m)
    (bad : ¬ Pass x.code m) : ∀ n : ℕ, 2*m ≤ n → ¬ Pass x.code n := by
  intro n hn h
  exact bad (descend x hx m n hm hn (block_nonneg h (by omega : m ≤ n)))

variable {F : RHFamilyData}

/-- The fixed registry from the first checked Registry module. -/
abbrev Goal (P : Providers F) : Prop := Stage01 (full P)

def Sizes (P : Providers F) : Prop :=
  ∀ x : (family F).Object, Admissible (objectRow P x)

def Signs (P : Providers F) : Prop :=
  ∀ x : Option (family F).Object, Test (source P x)

theorem source_admissible (P : Providers F) (hp : Sizes P) :
    ∀ x, Admissible (source P x)
  | none => zeta_admissible
  | some x => hp x

theorem full_descent (P : Providers F) (hp : Sizes P) : Descent (source P) :=
  fun x => row_descent (source P x) (source_admissible P hp x).1

theorem stage01_iff_signs (P : Providers F) (hp : Sizes P) :
    Goal P ↔ Signs P := by
  change PartA (full P) ↔ Signs P
  rw [full_iff P (full_descent P hp)]
  constructor
  · intro h x
    exact test_of_all (source P x) (h x)
  · intro h x
    exact test_to_pass (source P x) (source_admissible P hp x) (h x)

/-- A finite negative integer test at the zeta anchor refutes this goal,
independently of all provider choices and bounds. -/
theorem zeta_test_necessary (P : Providers F) (h : Goal P) : Test zeta :=
  zeta_iff_test.mp (zeta_necessary P h)

end URHConditional.StageOne
