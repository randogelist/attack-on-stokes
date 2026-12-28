import Embedding
import Coupling

/-! The two remaining inputs to the universal estimate are explicit. -/
noncomputable section
namespace Peng.Cert
open Finset Real Function OMA.S_arxiv_2606_27606

/-- Positive-shift inequality for arbitrary nonnegative finite sequences. -/
def PositiveYoung : Prop :=
  ∀ Z : ℤ → ℝ, HasFiniteSupport Z → (∀ i, 0 ≤ Z i) →
    ∀ S : Finset ℤ, (∀ n ∈ S, 0 < n) →
      (∑ n ∈ S, (autocorr Z n)^3) ≤ gamma * (∑ᶠ i, Z i * Real.sqrt (Z i))^4

lemma liftZ_mass {N : ℕ} {Z : ℕ → ℝ} (cut : ∀ i, N < i → Z i = 0) :
    (∑ᶠ i, liftZ N Z i * Real.sqrt (liftZ N Z i)) =
      ∑ i ∈ Icc 1 N, Z i * Real.sqrt (Z i) := by
  let f := fun i : ℤ => liftZ N Z i * Real.sqrt (liftZ N Z i)
  have he : support f ⊆ ↑(asInts N) := by
    intro i hi
    exact liftZ_support N Z (show i ∈ support (liftZ N Z) from
      fun hz => hi (by simp [f,hz]))
  change (∑ᶠ i, f i) = _
  rw [finsum_eq_sum_of_support_subset f he, asInts, sum_image (by
    intro i _ j _ h; exact Int.ofNat_injective h)]
  refine sum_congr rfl fun b hb => ?_
  unfold f
  rw [liftZ_cast cut (mem_Icc.mp hb).1]

namespace Row

def dprod (w : Row) (x : ℕ → ℝ) (N : ℕ) (q : ℝ) :=
  (∑ a ∈ indices N q, w.dX x a) * (∑ b ∈ indices N q, w.dV x b)
def jprod (w : Row) (x : ℕ → ℝ) (N : ℕ) (q : ℝ) :=
  (∑ a ∈ Icc 1 N, w.jX x q a) * (∑ b ∈ Icc 1 N, w.jV x q b)

variable {N : ℕ} {x : ℕ → ℝ} {w : Row}

lemma vanish (w : Row) (cut : ∀ i, N < i → x i = 0) (q : ℝ) :
    ∀ i, N < i → w.Z x q i = 0 := by
  intro i hi
  simp [Z,y,cut i hi]

lemma znn (w : Row) (hx : ∀ i, 0 ≤ x i) (q : ℝ) (i : ℕ) : 0 ≤ w.Z x q i :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx i)) (Real.exp_pos _).le

lemma dprod_nn (w : Row) (hx : ∀ i, 0 ≤ x i) (N : ℕ) (q : ℝ) : 0 ≤ w.dprod x N q :=
  mul_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i) (Real.exp_pos _).le)
    (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

lemma jprod_nn (w : Row) (hx : ∀ i, 0 ≤ x i) (N : ℕ) (q : ℝ) : 0 ≤ w.jprod x N q := by
  have hp (i : ℕ) : 0 ≤ w.psi i q :=
    mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  exact mul_nonneg
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hx i) (hp i)) (Real.exp_pos _).le)
    (sum_nonneg fun i _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hp i)) (Real.exp_pos _).le)

lemma shifted (young : PositiveYoung) (w : Row) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (q : ℝ) (S : Finset ℤ) (hs : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, (autocorr (liftZ N (w.Z x q)) n)^3) ≤ gamma * (w.jprod x N q)^2 := by
  have he := young _ (liftZ_finite N _) (liftZ_nn N (w.znn hx q)) S hs
  rw [liftZ_mass (w.vanish cut q)] at he
  have hm : (∑ i ∈ Icc 1 N, w.Z x q i * Real.sqrt (w.Z x q i)) ≤
      Real.sqrt (w.jprod x N q) :=
    weighted_cauchy _ x (fun i => w.phi i q) (fun i => w.t*Real.log i)
      (fun i _ => hx i) (fun i _ => (Real.exp_pos _).le)
  have hh := pow_le_pow_left₀ (sum_nonneg fun i _ =>
    mul_nonneg (w.znn hx q i) (Real.sqrt_nonneg (w.Z x q i))) hm 4
  rw [show (4:ℕ) = 2*2 by decide, pow_mul (Real.sqrt _),Real.sq_sqrt (w.jprod_nn hx _ _)] at hh
  exact he.trans (mul_le_mul_of_nonneg_left hh (by unfold gamma; positivity))

lemma left_sum (w : Row) (cut : ∀ i, N < i → x i = 0) (q : ℝ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.left x a b q) =
      w.p * (w.M * ∑ a ∈ indices N q,
        y x a * autocorr (liftZ N (w.Z x q)) a) := by
  rw [← sum_hits]
  simp only [corr_shift (w.vanish cut q),left, mul_sum]

lemma right_sum (w : Row) (cut : ∀ i, N < i → x i = 0) (q : ℝ) :
    (∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, w.right x a b q) =
      w.p * ((w.M-1) * (∑ a ∈ indices N q, y x a) * autocorr (liftZ N (w.Z x q)) 0 +
        w.B * (w.z^2 * w.dprod x N q + 2*w.jprod x N q/w.z) / 3) := by
  have he : autocorr (liftZ N (w.Z x q)) 0 = ∑ b ∈ Icc 1 N, (w.Z x q b)^2 := by
    simpa only [Nat.cast_zero,zero_add,pow_two] using corr_shift (w.vanish cut q) 0
  rw [he,dprod,jprod,← sum_hits,← sum_hits,← sum_hits]
  simp only [right, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_mul]
  ring

lemma pointwise (young : PositiveYoung) (hw : w.Regular) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) : w.Pointwise N x := by
  intro q
  rw [w.left_sum cut q, w.right_sum cut q]
  apply mul_le_mul_of_nonneg_left _ hw.1.le
  have he : w.M = walkMoment (Icc 1 74) w.lam :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  exact coupling (indices N q) (y x) (liftZ N (w.Z x q)) (Icc 1 74) w.lam
    (liftZ_finite N _) (liftZ_nn N (w.znn hx q))
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i))
    (fun _ hi _ hj => indices_double hi hj)
    (fun _ hj => (mem_Icc.mp hj).1)
    (fun i _ => lam_nonneg hw i) (lam_sum hw)
    (w.dprod_nn hx N q) (w.jprod_nn hx N q) w.B_nn hw.2.2.2.2.2.2.2.1
    (weighted_cauchy_one _ x (fun i => w.u*Real.log i) (fun i _ => hx i))
    (shifted young w hx cut q) w.B_cube

end Row

/-- Exact conditional reduction with the finite-sequence assumptions of Peng 3.4. -/
theorem peng_2002927 (box : CompactMargins) (young : PositiveYoung)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x := by
  have he {w : Row} (hw : w.Regular) : w.Estimate N x :=
    Row.integrate hw (Row.pointwise young hw hx cut)
  exact bound_of_rows box N x hx cut (he regular1) (he regular2) (he regular3) (he regular4)

end Peng.Cert
