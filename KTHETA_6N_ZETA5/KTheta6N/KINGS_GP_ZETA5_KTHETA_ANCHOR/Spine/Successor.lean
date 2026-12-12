import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Separation
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Farey

/-!
BX02 and BX30. From the quantitative gap to a strictly positive
transition for every sufficiently large cap and every allowed larger cap.
The same input excludes the specified Apéry zero-slope obstruction.
-/
namespace KThetaAnchor.Successor
open Anchor Separation Farey Filter
noncomputable section

def GapAt (x : ℝ) (d B : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ B → ∀ p : ℤ,
    1 / (B : ℝ)^d < |(q : ℝ)*x - p|

variable {x : ℝ} {d B C : ℕ}

theorem int_gap (hg : GapAt x d B) {q : ℤ} (hq : 1 ≤ q) (hb : q ≤ B) (p : ℤ) :
    1 / (B : ℝ)^d < |(q : ℝ)*x - p| := by
  have hh := hg q.toNat (by omega) (by omega) p
  have he : (q.toNat : ℝ) = (q : ℝ) := by
    exact_mod_cast (show (q.toNat : ℤ) = q by omega)
  rw [he] at hh
  exact hh

theorem exists_pair (hb : 0 < B) (hg : GapAt x d B) :
    ∃ F : Pair (B : ℤ), F.Inside x := by
  have hb' : (0 : ℝ) < B := by exact_mod_cast hb
  have hi : (1 : ℤ) ≤ B := by omega
  apply bracket_of_positive hi
  refine (show (0 : ℝ) < ((B : ℤ) : ℝ) * (1 / (B : ℝ)^d) by positivity).trans_le ?_
  apply le_csInf
  · exact ⟨_, 0, 1, le_rfl, hi, rfl⟩
  · rintro _ ⟨p,q,hq,hbq,rfl⟩
    exact mul_le_mul_of_nonneg_left (int_gap hg hq hbq p).le (by positivity)

private theorem test_bound (hC : B^d + B ≤ C) {b e : ℤ} (hb : 1 ≤ b) (hB : b ≤ B)
    {t : ℝ} (ht : 1 / (B : ℝ)^d < t) (ht' : 0 < t) :
    1 < (cut C b e : ℝ)*t := by
  have h0 : 0 < B := by omega
  have h1 := (cut_bounds C e (show 0 < b from hb)).2
  have h2 : (B : ℤ)^d + B ≤ (C : ℤ) := by exact_mod_cast hC
  have h3 : (B : ℝ)^d ≤ (cut C b e : ℝ) := by
    exact_mod_cast (show (B : ℤ)^d ≤ cut C b e by omega)
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp ht).trans_le
    (mul_le_mul_of_nonneg_left h3 ht'.le)

theorem jump (hg : GapAt x d B) (hC : B^d + B ≤ C)
    (F : Pair (B : ℤ)) (G : Pair (C : ℤ)) (hf : F.Inside x) (hh : G.Inside x) :
    (T F G).Positive := by
  have hl := int_gap hg F.hb F.hbB F.a
  have hr := int_gap hg F.hd F.hdB F.c
  rw [abs_of_pos (show 0 < (F.b : ℝ)*x-F.a from hf.1)] at hl
  rw [abs_sub_comm, abs_of_pos (show 0 < (F.c : ℝ)-F.d*x from hf.2)] at hr
  apply (BX01_test F G (by omega) hf hh).mpr
  exact ⟨test_bound hC F.hb F.hbB hl hf.1, test_bound hC F.hd F.hdB hr hf.2⟩

/-- Put B=16R² to recover the right side 8R²/P. -/
theorem zero_slope (hb : 0 < B) (hg : GapAt x d B) {P : ℕ}
    (hP : B^(d+1) ≤ P) (L : ℕ) (hl : 1 ≤ L) (hlb : L ≤ B) (p : ℤ) :
    ¬ |(L : ℝ)*x-p| ≤ (B : ℝ)/(2*P) := by
  have hp : 0 < P := (pow_pos hb _).trans_le hP
  have hp' : (B : ℝ)^(d+1) ≤ P := by exact_mod_cast hP
  have hsmall : (B : ℝ)/(2*P) ≤ 1/(B : ℝ)^d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
    exact hp'.trans (by linarith [show (0 : ℝ) < P by positivity])
  exact not_le.mpr (hsmall.trans_lt (hg L hl hlb p))

def Jumps (x : ℝ) (d : ℕ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ C : ℕ, B^d + B ≤ C →
    ∃ (F : Pair (B : ℤ)) (G : Pair (C : ℤ)), F.Inside x ∧ G.Inside x ∧ (T F G).Positive

def Exclusion (x : ℝ) (d : ℕ) : Prop :=
  ∀ᶠ B : ℕ in atTop, ∀ P : ℕ, B^(d+1) ≤ P →
    ∀ L : ℕ, 1 ≤ L → L ≤ B → ∀ p : ℤ, ¬ |(L : ℝ)*x-p| ≤ (B : ℝ)/(2*P)

theorem transfer (h : MultiplicativeGap x d) : Jumps x d ∧ Exclusion x d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  constructor
  · unfold Jumps
    filter_upwards [eventually_ge_atTop (max N 1)] with B hb
    intro C hc
    obtain ⟨F,hf⟩ := exists_pair (by omega) (hN B (by omega))
    obtain ⟨G,hg⟩ := exists_pair (by omega) (hN C (by omega))
    exact ⟨F,G,hf,hg,jump (hN B (by omega)) hc F G hf hg⟩
  · unfold Exclusion
    filter_upwards [eventually_ge_atTop (max N 1)] with B hb
    exact fun _ hp => zero_slope (by omega) (hN B (by omega)) hp

theorem BX02 (h : ∀ δ : ℝ, 0 < δ → δ < 3409/3750 → SpectralData x δ (1674/25)) :
    Jumps x 441 ∧ Exclusion x 441 := transfer (bx02Interior h).2.1

theorem BX30 (h : SpectralData x (151/125) (5628/100)) :
    Jumps x 279 ∧ Exclusion x 279 := transfer (bx30 h).2.1

end
end KThetaAnchor.Successor
