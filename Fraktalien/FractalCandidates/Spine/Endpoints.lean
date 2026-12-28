import FractalCandidates.Spine.Cases
import FractalCandidates.Spine.Fat
import FractalCandidates.Spine.Laws

/-! Public statements and proofs for the nine indexed endpoints. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace FractalCandidates

structure ScaleResult : Prop where
  estimates : ScaleSpec
  zeta : ∀ n : ℕ, (w n : ℂ) =
    riemannZeta ((2*n+5 : ℕ) : ℂ) - riemannZeta ((2*n+7 : ℕ) : ℂ)
  tails : ∀ n, HasSum (fun i => w (i+n)) (S n)
  ratio : Tendsto (fun n => w n / S (n+1)) atTop (𝓝 3)
  tailLimit : Tendsto (fun n => (4 : ℝ)^n * S (n+1)) atTop (𝓝 (1/128 : ℝ))
  weightLimit : Tendsto (fun n => (4 : ℝ)^n * w n) atTop (𝓝 (3/128 : ℝ))

theorem BX01 : ScaleResult :=
  ⟨scale, ZetaScale.w_zeta, scale.tail, scale.ratio_limit,
    scale.shifted_asymp, scale.weight_asymp⟩

def AlphabetResult : Prop :=
  ∀ {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Fin q → E} {δ L B : ℝ}, Alphabet d δ L B → CodeSpec d

theorem BX02 : AlphabetResult := by
  intro q E _ _ _ d δ L B hd
  exact bx02_of_scale BX01.estimates hd

private theorem smallAlphabet (m : ℕ) (hl : 1 ≤ m) (hr : m ≤ 2) :
    Alphabet (fun _ => num m) 1 m m := by
  refine ⟨by omega, by norm_num, by positivity, ?_, ?_, ?_, ?_⟩
  · have hh : (m : ℝ) ≤ 2 := by exact_mod_cast hr
    linarith
  · intro _ i
    rw [Real.norm_of_nonneg (num_bounds m i).1]
    exact (num_bounds m i).2
  · intro _ i j hij
    rw [Real.dist_eq]
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : num m i + 1 ≤ num m j := by
        unfold num
        exact_mod_cast (show i.val + 1 ≤ j.val from h)
      linarith [neg_le_abs (num m i - num m j)]
    · have h' : num m j + 1 ≤ num m i := by
        unfold num
        exact_mod_cast (show j.val + 1 ≤ i.val from h)
      linarith [le_abs_self (num m i - num m j)]
  · intro _ i j
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(num_bounds m i).1, (num_bounds m i).2,
      (num_bounds m j).1, (num_bounds m j).2]

theorem small_dimension (m : ℕ) (hl : 1 ≤ m) (hr : m ≤ 2) :
    dimH (range (digits m 0)) = ENNReal.ofReal (Real.log (m+1 : ℕ) / Real.log 4) := by
  have he : digits m 0 = code (fun _ => num m) := by
    funext a
    simp only [digits, series, code, Nat.add_zero, smul_eq_mul]
  rw [he]
  exact (BX02 (smallAlphabet m hl hr)).dimension

structure SumResult : Prop where
  representation : ∀ m, sumset m = range (digits m 0)
  unique : ∀ m, m ≤ 3 → Function.Injective (digits m 0)
  binary : dimH K = ENNReal.ofReal (1 / 2)
  ternary : dimH (sumset 2) = ENNReal.ofReal (Real.log 3 / Real.log 4)
  test : ∀ a b c : Bits, passes (k a) (k b) (k c) ↔ ∀ n,
    (a n).val + (b n).val + (c n).val = 1 ∨ (a n).val + (b n).val + (c n).val = 2

theorem BX03 : SumResult := by
  refine ⟨sumset_eq scale, fun m hm => digits_inj scale hm 0, ?_, ?_, triple_test scale⟩
  · change dimH (range (digits 1 0)) = _
    rw [small_dimension 1 (by decide) (by decide)]
    rw [show ((1+1 : ℕ) : ℝ) = 2 by norm_num, binary_log_ratio]
  · rw [sumset_eq scale]
    rw [small_dimension 2 (by decide) (by decide), show ((2+1 : ℕ) : ℝ) = 3 by norm_num]

theorem BX04 : FatSpec := fat scale

def IntervalResult : Prop := ∀ m : ℕ, 4 ≤ m → sumset m = Icc 0 (S 0 * m)

theorem BX05 : IntervalResult := sumset_interval scale

structure PlaneResult : Prop where
  roots : ∀ z : ℂ, z ∈ R ↔
    ∃ d : ℕ → ℂ, (∀ n, d n ^ 6 = 1) ∧ (∑' n, w n • d n) = z
  bijection : BijOn tripleMap passing R
  dimension : dimH R = ENNReal.ofReal (Real.log 6 / Real.log 4)
  rotations : ∀ u : ℂ, u ^ 6 = 1 → (fun z => u*z) '' R = R
  conjugation : (fun z => star z) '' R = R

theorem BX06 : PlaneResult := by
  refine ⟨mem_plane, plane_bij scale, ?_, fun _ hu => rotation scale hu, reflection scale⟩
  simpa only [R, plane, Nat.cast_ofNat] using (BX02 dirAlphabet).dimension

structure ProjectionResult : Prop where
  parameter : threshold 0 = 2 * A 7 / (A 5 - A 7)
  limit : Tendsto threshold atTop (𝓝 (2/3 : ℝ))
  normalization : ∀ θ ∈ Icc 0 (Real.pi/6),
    proj θ '' R = (fun x => Real.cos θ * x) '' normalized (slope θ) 0
  exactInterval : ∀ θ ∈ Icc 0 (Real.pi/6),
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      1 - threshold 0 ≤ slope θ ∧ slope θ ≤ threshold 0
  angles : ∀ θ ∈ Icc 0 (Real.pi/6),
    proj θ '' R = Icc (-S 0 * Real.cos θ) (S 0 * Real.cos θ) ↔
      θ ∈ Icc (angle (1 - threshold 0)) (angle (threshold 0))

theorem BX07 : ProjectionResult :=
  ⟨rfl, threshold_limit scale, fun _ h => projection_scale scale h,
    fun _ h => full_shadow scale h, fun _ h => angle_criterion scale h⟩

structure ShadowResult : Prop where
  finite : ∀ θ ∈ Icc 0 (Real.pi/6), slope θ ∈ Ioo (1/3) (2/3) →
    ∃ N, PrefixCover (proj θ '' R) N
  examples : CasesSpec
  atThirty : FiberSpec

theorem BX08 : ShadowResult :=
  ⟨fun _ h => finite_shadows scale h, bx08_cases, bx08_fibers scale⟩

theorem BX09 : LawSpec :=
  laws scale (series_continuous scale (num 3) 0) (digits_inj scale (m := 3) le_rfl 0)
    (BX03.representation 3).symm BX04.volume_eq

end FractalCandidates

end
