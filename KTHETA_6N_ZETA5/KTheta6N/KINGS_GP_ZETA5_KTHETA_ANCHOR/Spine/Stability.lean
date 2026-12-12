import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Anchor
import Mathlib.Tactic.FieldSimp

/-! BX04. Stability of the scaled score, and the integer version of (R).
Quantifying over all integer translates p gives the same test as taking the
least absolute residue. The pole approximation is an explicit hypothesis. -/

namespace KThetaAnchor.Stability
open KThetaAnchor.Anchor
noncomputable section

variable {B : ℤ} {x y : ℝ}

private theorem inhabited_errors (hB : 1 ≤ B) (x : ℝ) : (errors B x).Nonempty :=
  ⟨_, 0, 1, le_rfl, hB, rfl⟩

theorem error_bound (p q : ℤ) (hq : 1 ≤ q) (hqB : q ≤ B) (x : ℝ) :
    score B x ≤ (B : ℝ) * |(q : ℝ) * x - p| := by
  have hp : (0 : ℝ) ≤ B := by exact_mod_cast (show 0 ≤ B by omega)
  refine csInf_le ?_ (show (B : ℝ) * |(q : ℝ) * x - p| ∈ errors B x from
    ⟨p, q, hq, hqB, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨p',q',_,_,rfl⟩
  exact mul_nonneg hp (abs_nonneg _)

private theorem score_one_side (hB : 1 ≤ B) (x y : ℝ) :
    score B x - score B y ≤ (B : ℝ)^2 * |x-y| := by
  suffices hh : score B x - (B : ℝ)^2 * |x-y| ≤ score B y by linarith only [hh]
  refine le_csInf (inhabited_errors hB y) ?_
  rintro _ ⟨p,q,hq,hqB,rfl⟩
  have hp : (0 : ℝ) ≤ B := by exact_mod_cast (show 0 ≤ B by omega)
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast (show 0 ≤ q by omega)
  have hc : (q : ℝ) ≤ B := by exact_mod_cast hqB
  have he : |(q : ℝ)*x-p| ≤ |(q : ℝ)*y-p| + (B : ℝ)*|x-y| := by
    calc
      _ = |((q : ℝ)*y-p) + (q : ℝ)*(x-y)| := by congr 1; ring
      _ ≤ |(q : ℝ)*y-p| + |(q : ℝ)*(x-y)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg hq']
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  have hs := (error_bound p q hq hqB x).trans (mul_le_mul_of_nonneg_left he hp)
  linarith only [hs]

theorem score_lipschitz (hB : 1 ≤ B) (x y : ℝ) :
    |score B x - score B y| ≤ (B : ℝ)^2 * |x-y| := by
  have hs := score_one_side hB y x
  rw [abs_sub_comm y x] at hs
  exact abs_le.mpr ⟨by linarith only [hs], score_one_side hB x y⟩

/-- A fixed excess over one third at arbitrarily late indices. -/
def Margin (z : ℕ → ℝ) : Prop :=
  ∃ t : ℝ, 1/3 < t ∧ ∀ J : ℕ, ∃ j ≥ J, t < z j

def Near (z w : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, |z j - w j| < ε

private theorem margin_pass {z w : ℕ → ℝ} (h : Near z w) (hz : Margin z) :
    Margin w := by
  obtain ⟨t,ht,hs⟩ := hz
  let u := (t + 1/3)/2
  have hu : 1/3 < u := by dsimp [u]; linarith only [ht]
  have hu' : 0 < t-u := by dsimp [u]; linarith only [ht]
  obtain ⟨K,hK⟩ := h (t-u) hu'
  refine ⟨u,hu,?_⟩
  intro J
  obtain ⟨j,hj,hzj⟩ := hs (max J K)
  have hc := (abs_lt.mp (hK j ((le_max_right _ _).trans hj))).2
  exact ⟨j,(le_max_left _ _).trans hj,by linarith only [hc,hzj]⟩

theorem margin_iff {z w : ℕ → ℝ} (h : Near z w) : Margin z ↔ Margin w := by
  refine ⟨margin_pass h, margin_pass ?_⟩
  intro ε he
  obtain ⟨J,hJ⟩ := h ε he
  exact ⟨J,fun j hj => by rw [abs_sub_comm]; exact hJ j hj⟩

def Accurate (x : ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, (cap j : ℝ)^2 * |x - r j| < ε

theorem score_margin {r : ℕ → ℝ} (h : Accurate x r) :
    H3 x ↔ Margin (fun j => score (cap j) (r j)) := by
  change Margin (fun j => score (cap j) x) ↔ _
  apply margin_iff
  intro ε he
  obtain ⟨J,hJ⟩ := h ε he
  exact ⟨J,fun j hj => (score_lipschitz (cap_ge_one j) x (r j)).trans_lt (hJ j hj)⟩

def ratio (U V : ℕ → ℤ) (j : ℕ) : ℝ := (U j : ℝ) / V j

/-- (R), expanded over all integer translates. No division in the test. -/
def Residues (U V : ℕ → ℤ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧ ∀ J : ℕ, ∃ j ≥ J, ∀ p q : ℤ, 1 ≤ q → q ≤ cap j →
    ((h : ℤ)+3) * V j < 3*(h : ℤ)*cap j*|q*U j - p*V j|

theorem clear_threshold (h : ℕ) (hh : 1 ≤ h) (U V p q : ℤ) (hV : 0 < V) :
    threshold h < (B : ℝ)*|(q : ℝ)*((U : ℝ)/V)-p| ↔
      ((h : ℤ)+3)*V < 3*(h : ℤ)*B*|q*U-p*V| := by
  have hp : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hv : (0 : ℝ) < V := by exact_mod_cast hV
  let c : ℝ := 3*(h : ℝ)*V
  have hc : 0 < c := by dsimp [c]; positivity
  have hl : c*threshold h = ((h : ℝ)+3)*V := by
    unfold threshold
    dsimp [c]
    field_simp <;> ring
  have hr : c*((B : ℝ)*|(q : ℝ)*((U : ℝ)/V)-p|) =
      3*(h : ℝ)*B*|(q : ℝ)*U-(p : ℝ)*V| := by
    have he : (q : ℝ)*((U : ℝ)/V)-p = ((q : ℝ)*U-(p : ℝ)*V)/V := by
      field_simp <;> ring
    rw [he, abs_div, abs_of_pos hv]
    dsimp [c]
    field_simp <;> ring
  constructor
  · intro ht
    have h' := mul_lt_mul_of_pos_left ht hc
    rw [hl,hr] at h'
    exact_mod_cast h'
  · intro ht
    by_contra hn
    have hback := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hc.le
    rw [hl,hr] at hback
    exact (not_lt_of_ge hback) (by exact_mod_cast ht)

private theorem threshold_exists {t : ℝ} (ht : 1/3 < t) :
    ∃ h : ℕ, 1 ≤ h ∧ threshold h < t := by
  have hd : 0 < t - 1/3 := sub_pos.mpr ht
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (t - 1/3))
  have hk' : (0 : ℝ) < k := (one_div_pos.mpr hd).trans hk
  have hk'' : 0 < k := by exact_mod_cast hk'
  have he : 1 / (k : ℝ) < t - 1/3 := by
    apply (div_lt_iff₀ hk').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp hk
  exact ⟨k,hk'',by unfold threshold; linarith only [he]⟩

/-- The gap may shrink from 1/h to 1/(2h) on the way back. This avoids
assuming that any abstract infimum is attained. -/
theorem BX04 {U V : ℕ → ℤ} (hV : ∀ j, 0 < V j)
    (h : Accurate x (ratio U V)) : H3 x ↔ Residues U V := by
  rw [score_margin h]
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨k,hk,hkt⟩ := threshold_exists ht
    refine ⟨k,hk,?_⟩
    intro J
    obtain ⟨j,hj,hz⟩ := hs J
    refine ⟨j,hj,?_⟩
    intro p q hq hqB
    exact (clear_threshold (B := cap j) k hk (U j) (V j) p q (hV j)).mp
      ((hkt.trans hz).trans_le (error_bound p q hq hqB (ratio U V j)))
  · rintro ⟨k,hk,hs⟩
    have hp : 0 < k := hk
    have ht : 1/3 < threshold k := by
      unfold threshold
      exact lt_add_of_pos_right _ (by positivity)
    refine ⟨(1/3 + threshold k)/2,by linarith only [ht],?_⟩
    intro J
    obtain ⟨j,hj,hz⟩ := hs J
    have hb : threshold k ≤ score (cap j) (ratio U V j) := by
      refine le_csInf (inhabited_errors (cap_ge_one j) _) ?_
      rintro _ ⟨p,q,hq,hqB,rfl⟩
      exact ((clear_threshold (B := cap j) k hk (U j) (V j) p q (hV j)).mpr
        (hz p q hq hqB)).le
    exact ⟨j,hj,(show (1/3 + threshold k)/2 < threshold k by linarith only [ht]).trans_le hb⟩

end
end KThetaAnchor.Stability
