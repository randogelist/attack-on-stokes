import CanonicalURH.M149Transfer.Spine.Gram
import CanonicalURH.M149Transfer.Spine.Rate

/-! The grid and cost of (82). Refinement is by divisibility, not by ≤. -/
set_option autoImplicit false
noncomputable section
namespace UniversalRHTransfer

def Grid (J : ℕ) (z : ℂ) : Prop :=
  |z.re| ≤ 1/2 ∧ |z.im| ≤ 3/4 ∧
  ∃ a b : ℤ, z.re * (4 * (J : ℝ)) = a ∧ z.im * (4 * (J : ℝ)) = b

def margin (z : ℂ) : ℝ := min |z.re| (1/2 - |z.re|)

theorem quarter_grid (J : ℕ) : Grid J (1/4) := by
  rw [quarter_real]
  refine ⟨?_, ?_, (J : ℤ), 0, ?_, ?_⟩ <;>
    simp only [Complex.ofReal_re, Complex.ofReal_im] <;> norm_num <;> ring

theorem quarter_margin : margin (1/4) = 1/4 := by
  rw [quarter_real]
  simp only [margin, Complex.ofReal_re]
  norm_num [min_def]

theorem grid_refines {J K : ℕ} {z : ℂ} (hd : J ∣ K) (hz : Grid J z) : Grid K z := by
  obtain ⟨n,rfl⟩ := hd
  obtain ⟨hx,hy,a,b,ha,hb⟩ := hz
  refine ⟨hx,hy,a * n,b * n,?_,?_⟩
  · push_cast
    rw [← ha]
    ring
  · push_cast
    rw [← hb]
    ring

namespace Blocks
variable {L : ℕ} (B : Blocks L)

def scores (J : ℕ) : Set ℝ :=
  {x | ∃ z, Grid J z ∧ x = margin z ^ (2*L) * B.price J z}

def score (J : ℕ) : ℝ := sSup (B.scores J)

theorem scores_nonempty (J : ℕ) : (B.scores J).Nonempty :=
  ⟨margin (1/4) ^ (2*L) * B.price J (1/4), 1/4, quarter_grid J, rfl⟩

theorem score_bound (J : ℕ) (z : ℂ) (hz : Grid J z) :
    margin z ^ (2*L) * B.price J z ≤ B.cost J (unitPoly L) := by
  have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
  have he : margin z ≤ 1 :=
    (min_le_left _ _).trans (hz.1.trans (by norm_num))
  exact (mul_le_of_le_one_left (B.price_nonneg J z) (pow_le_one₀ hm he)).trans
    (B.price_le J z (unitPoly L) (eval_unitPoly _ _))

theorem at_most_score {J : ℕ} {z : ℂ} (h : Grid J z) :
    margin z ^ (2*L) * B.price J z ≤ B.score J := by
  unfold score
  refine le_csSup ?_ (show margin z ^ (2*L) * B.price J z ∈ B.scores J from ⟨z,h,rfl⟩)
  refine ⟨B.cost J (unitPoly L), ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact B.score_bound J w hw

theorem score_le {J : ℕ} {r : ℝ}
    (h : ∀ z, Grid J z → margin z ^ (2*L) * B.price J z ≤ r) :
    B.score J ≤ r := by
  refine csSup_le (B.scores_nonempty J) ?_
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

theorem score_nonneg (J : ℕ) : 0 ≤ B.score J := by
  have h := B.at_most_score (quarter_grid J)
  rw [quarter_margin] at h
  exact le_trans (mul_nonneg (by positivity) (B.price_nonneg _ _)) h

theorem score_refines {J K : ℕ} (_hj : 1 ≤ J) (hk : 1 ≤ K) (hd : J ∣ K) :
    B.score J ≤ B.score K := by
  have hle : J ≤ K := Nat.le_of_dvd hk hd
  apply B.score_le
  intro z hz
  have hm : 0 ≤ margin z := le_min (abs_nonneg _) (sub_nonneg.mpr hz.1)
  exact (mul_le_mul_of_nonneg_left (B.price_mono hle z) (pow_nonneg hm _)).trans
    (B.at_most_score (grid_refines hd hz))

def quarterFactor (L : ℕ) : ℝ := ((L : ℝ)+1) / ((1/4 : ℝ)^(2*L))

theorem mu_le_score (J : ℕ) : B.mu J ≤ quarterFactor L * B.score J := by
  have h := B.at_most_score (quarter_grid J)
  rw [quarter_margin, mul_comm ((1/4 : ℝ)^(2*L))] at h
  have hp : (0 : ℝ) < (1/4 : ℝ)^(2*L) := by positivity
  calc
    B.mu J ≤ ((L : ℝ)+1) * B.price J (1/4) := B.mu_le_price J
    _ ≤ ((L : ℝ)+1) * (B.score J / (1/4 : ℝ)^(2*L)) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr h) (by positivity)
    _ = quarterFactor L * B.score J := by unfold quarterFactor; ring

theorem rates (h : Sublog B.score) :
    PolyCap B.mu ∧ SmallOften B.mu ∧ SubquadraticOften B.score :=
  rates_of_sublog (C := quarterFactor L) (by unfold quarterFactor; positivity)
    (fun j _ => B.mu_le_score j) h

end Blocks
end UniversalRHTransfer
end
