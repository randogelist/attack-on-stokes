import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorRows
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Rational iterates of the even binomial row

The operator sends an individual Dirichlet site to three sites with
dyadic coefficients. This gives rationality at every finite stage.
The contraction estimate controls convergence uniformly in the index.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter OZDIAsym.OddDensity
open scoped Topology

def iterateRow : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | N + 1 => fun k => forcing k + P (iterateRow N) k

def dirichletSite (n k : ℕ) : ℝ := 1 / (n : ℝ) ^ (2 * k + 3)

theorem dirichletSite_row (n : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    HasSum (fun j => rowWeight k j * dirichletSite n j)
      (dirichletSite (2 * n - 1) k + dirichletSite (2 * n + 1) k) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsub : 1 ≤ 2 * n := by omega
  simpa only [rowWeight, dirichletSite, Nat.cast_sub hsub, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using even_row k (n : ℝ) hx

/-- A site at n splits between 2n and its two neighbors. -/
theorem P_dirichletSite (n : ℕ) (hn : 2 ≤ n) :
    P (dirichletSite n) = fun k =>
      (dirichletSite (2 * n - 1) k + dirichletSite (2 * n + 1) k) / 2 +
        dirichletSite (2 * n) k := by
  funext k
  have hdiag : (1 / 2 : ℝ) ^ (2 * k + 2) * dirichletSite n k =
      2 * dirichletSite (2 * n) k := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    unfold dirichletSite
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, one_div_pow,
      show 2 * k + 3 = 2 * k + 2 + 1 by omega, pow_succ (2 : ℝ) (2 * k + 2)]
    field_simp
  unfold P D
  rw [(dirichletSite_row n hn k).tsum_eq, hdiag]
  ring

/-- The operations needed to build the iterates from individual sites. -/
inductive FiniteSiteSum : (ℕ → ℝ) → Prop where
  | zero : FiniteSiteSum (fun _ => 0)
  | site (n : ℕ) (hn : 2 ≤ n) : FiniteSiteSum (dirichletSite n)
  | add {u v : ℕ → ℝ} (hu : FiniteSiteSum u) (hv : FiniteSiteSum v) :
      FiniteSiteSum (fun k => u k + v k)
  | half {u : ℕ → ℝ} (hu : FiniteSiteSum u) :
      FiniteSiteSum (fun k => u k / 2)

theorem FiniteSiteSum.rational {u : ℕ → ℝ} (hu : FiniteSiteSum u) (k : ℕ) :
    ∃ q : ℚ, u k = (q : ℝ) := by
  induction hu with
  | zero => exact ⟨0, by simp⟩
  | site n _ =>
    refine ⟨1 / (n : ℚ) ^ (2 * k + 3), ?_⟩
    simp only [dirichletSite, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast]
  | add _ _ ihu ihv =>
    obtain ⟨a, ha⟩ := ihu
    obtain ⟨b, hb⟩ := ihv
    exact ⟨a + b, by dsimp only; rw [ha, hb, Rat.cast_add]⟩
  | half _ ihu =>
    obtain ⟨a, ha⟩ := ihu
    exact ⟨a / 2, by dsimp only; rw [ha, Rat.cast_div, Rat.cast_ofNat]⟩

theorem FiniteSiteSum.summable {u : ℕ → ℝ} (hu : FiniteSiteSum u) (k : ℕ) :
    Summable (fun j => rowWeight k j * u j) := by
  induction hu with
  | zero => simp
  | site n hn => exact (dirichletSite_row n hn k).summable
  | add _ _ ihu ihv => simpa only [mul_add] using ihu.add ihv
  | half _ ihu => simpa only [mul_div_assoc] using (ihu.hasSum.div_const 2).summable

theorem FiniteSiteSum.apply_P {u : ℕ → ℝ} (hu : FiniteSiteSum u) :
    FiniteSiteSum (P u) := by
  induction hu with
  | zero =>
    have he : P (fun _ => 0) = fun _ => 0 := by
      funext k
      simp [P, D]
    rw [he]
    exact .zero
  | site n hn =>
    rw [P_dirichletSite n hn]
    exact .add (.half (.add (.site (2 * n - 1) (by omega))
      (.site (2 * n + 1) (by omega)))) (.site (2 * n) (by omega))
  | @add u v hu hv ihu ihv =>
    have he : P (fun k => u k + v k) = fun k => P u k + P v k := by
      funext k
      have hd : D (fun j => u j + v j) k = D u k + D v k := by
        unfold D
        simpa only [mul_add] using
          ((hu.summable k).hasSum.add (hv.summable k).hasSum).tsum_eq
      unfold P
      rw [hd]
      ring
    rw [he]
    exact .add ihu ihv
  | @half u hu ihu =>
    have he : P (fun k => u k / 2) = fun k => P u k / 2 := by
      funext k
      have hd : D (fun j => u j / 2) k = D u k / 2 := by
        unfold D
        simpa only [mul_div_assoc] using ((hu.summable k).hasSum.div_const 2).tsum_eq
      unfold P
      rw [hd]
      ring
    rw [he]
    exact .half ihu

theorem forcing_finiteSites : FiniteSiteSum forcing := by
  have he : forcing = fun k => dirichletSite 2 k + dirichletSite 3 k / 2 := by
    funext k
    simp only [forcing, dirichletSite, Nat.cast_ofNat]
  rw [he]
  exact .add (.site 2 le_rfl) (.half (.site 3 (by decide)))

theorem iterateRow_finiteSites (N : ℕ) : FiniteSiteSum (iterateRow N) := by
  induction N with
  | zero =>
    rw [iterateRow]
    exact .zero
  | succ N ih =>
    rw [iterateRow]
    exact .add forcing_finiteSites ih.apply_P

theorem iterateRow_rational (N k : ℕ) : ∃ q : ℚ, iterateRow N k = (q : ℝ) :=
  (iterateRow_finiteSites N).rational k

theorem iterateRow_geometric {B : ℝ} (hb : ∀ j, |centered j| ≤ B) (N k : ℕ) :
    |centered k - iterateRow N k| ≤ (139 / 216 : ℝ) ^ N * B := by
  induction N generalizing k with
  | zero => simpa only [iterateRow, sub_zero, pow_zero, one_mul] using hb k
  | succ N ih =>
    have he : centered k - iterateRow (N + 1) k =
        P centered k - P (iterateRow N) k := by
      rw [iterateRow, centered_fixed k]
      ring
    rw [he, pow_succ', mul_assoc]
    exact P_contraction ih k

theorem iterateRow_error (N k : ℕ) :
    |centered k - iterateRow N k| ≤ (139 / 216 : ℝ) ^ N * centered 0 := by
  apply iterateRow_geometric
  intro j
  have hpos : 0 ≤ centered j := by
    rw [← (centered_sites j).tsum_eq]
    exact tsum_nonneg fun _ => by positivity
  rw [abs_of_nonneg hpos]
  refine hasSum_le (fun i => ?_) (centered_sites j) (centered_sites 0)
  exact one_div_pow_le_one_div_pow_of_le
    (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by omega)

theorem iterateRow_tendsto (k : ℕ) :
    Tendsto (fun N => iterateRow N k) atTop (𝓝 (centered k)) := by
  have ht : Tendsto (fun N : ℕ => (139 / 216 : ℝ) ^ N * centered 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 139 / 216) (by norm_num)).mul_const (centered 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) ht
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact iterateRow_error N k

#print axioms P_dirichletSite
#print axioms iterateRow_rational
#print axioms iterateRow_error
#print axioms iterateRow_tendsto

end Secondgen.Admission.Anchored

end
