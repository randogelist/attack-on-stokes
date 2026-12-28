import CanonicalURH.M149Transfer.Spine.Threshold176
import CanonicalURH.M149Transfer.Spine.GridPath
import CanonicalURH.M149Transfer.Spine.Compact176

/-! Extraction of the moving vectors and a normalized limiting polynomial
for each interior point. All-level bounds precede subsequence extraction. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter

def Interior176 (z : ℂ) : Prop :=
  |z.re| ≤ 1/2 ∧ |z.im| ≤ 3/4 ∧ 0 < margin z

theorem interior176_quarter : Interior176 (1/4) :=
  ⟨(quarter_grid 1).1, (quarter_grid 1).2.1, by rw [quarter_margin]; norm_num⟩

/-- Select an integer height for any mark off the critical line. -/
theorem center176 (s : ℂ) (hs : 0 < s.re) (ht : s.re < 1) (ho : s.re ≠ 1/2) :
    ∃ y : ℤ, Interior176 (s - (1/2 + (y : ℂ) * Complex.I)) := by
  let y : ℤ := ⌊s.im + 1/2⌋
  have hy : (y : ℝ) ≤ s.im + 1/2 := Int.floor_le _
  have hy' : s.im + 1/2 < (y : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : |s.re - 1/2| < 1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpos : 0 < |s.re - 1/2| := abs_pos.mpr (sub_ne_zero.mpr ho)
  refine ⟨y, ?_⟩
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hre : (s - (1/2 + (y : ℂ) * Complex.I)).re = s.re - 1/2 := by
    rw [hhalf]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.intCast_im, mul_zero, zero_mul, sub_zero, add_zero]
  have him : (s - (1/2 + (y : ℂ) * Complex.I)).im = s.im - (y : ℝ) := by
    rw [hhalf]
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, mul_one, mul_zero, add_zero, zero_add]
  unfold Interior176 margin
  rw [hre,him]
  exact ⟨hx.le, abs_le.mpr ⟨by linarith, by linarith⟩,
    lt_min hpos (sub_pos.mpr hx)⟩

/-- Evaluation on the rectangle keeps normalized vectors away from zero. -/
theorem mass_lower178 {L J : ℕ} {w : ℂ} {q : Coeff L} (hg : Grid J w)
    (he : peval q w = 1) : 1 ≤ mass q * ((L : ℝ) + 1) := by
  have hw : ‖w‖ ≤ 1 := by
    have hr := pow_le_pow_left₀ (abs_nonneg _) hg.1 2
    have hi := pow_le_pow_left₀ (abs_nonneg _) hg.2.1 2
    rw [sq_abs] at hr hi
    have hs : ‖w‖^2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith only [hr,hi]
    nlinarith only [hs]
  have hb : evalMass L w ≤ (L : ℝ)+1 := by
    calc
      _ ≤ ∑ _i : Fin (L+1), (1 : ℝ) := by
        unfold evalMass
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_one₀ (norm_nonneg _)
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hw
      _ = _ := by simp
  have h := eval_le_mass q w
  rw [he, norm_one, one_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb (mass_nonneg q))

namespace Blocks
variable {L : ℕ} (B : Blocks L)

/-- Limit along a subsequence of a family controlled at all large levels. -/
def Trace176 (z : ℂ) (p : Coeff L) : Prop :=
  ∃ (q : ℕ → Coeff L) (w : ℕ → ℂ) (C : ℝ), 0 < C ∧
    (∀ k, Grid (k+1) (w k) ∧ peval (q k) (w k) = 1 ∧
       1 ≤ mass (q k) * ((L : ℝ)+1)) ∧
    Tendsto w atTop (nhds z) ∧
    (∀ᶠ k in atTop, mass (q k) ≤ C ∧ factor176 k * B.slice k (q k) ≤ C) ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (nhds p)

/-- The nonvanishing limit is chosen specifically for z. -/
def Witness176 (z : ℂ) : Prop :=
  ∃ p : Coeff L, B.Trace176 z p ∧ peval p z = 1

/-- Quantitative bounds for the very same vector at each grid point. -/
theorem cost_bound176 {k : ℕ} {a : ℝ} {w : ℂ}
    (hs : B.score176 k ≤ 1) (hw : Grid (k+1) w)
    (ha : 0 < a) (hm : a ≤ margin w ^ (2*L)) :
    B.cost176 k (B.vector176 k w) ≤ 1 / a := by
  have h := (B.score176_le_iff k 1).mp hs w hw
  rw [B.value176_cost] at h
  rw [le_div_iff₀ ha, mul_comm]
  exact (mul_le_mul_of_nonneg_right hm (B.cost176_nonneg k _)).trans h

theorem witness176_of_pass (h : ∀ᶠ k in atTop, B.score176 k ≤ 1)
    {z : ℂ} (hz : Interior176 z) : B.Witness176 z := by
  obtain ⟨w,hg,hm,hw⟩ := grid_path176 hz.1 hz.2.1 hz.2.2
  obtain ⟨ha,hb⟩ := grid_weight176 L hz.2.2 hm
  let a := (margin z / 2) ^ (2*L)
  let q := fun k => B.vector176 k (w k)
  let C := 1 / a / penalty176 L + 1 / a
  have hpa : 0 < 1 / a := one_div_pos.mpr ha
  have hpc : 0 < 1 / a / penalty176 L := div_pos hpa (penalty176_pos L)
  have he : ∀ᶠ k in atTop, mass (q k) ≤ C ∧ factor176 k * B.slice k (q k) ≤ C := by
    filter_upwards [h,hb] with k hk hb'
    have hc : B.cost176 k (q k) ≤ 1 / a := B.cost_bound176 hk (hg k) ha hb'
    have hp : mass (q k) ≤ 1 / a / penalty176 L := by
      rw [le_div_iff₀ (penalty176_pos L), mul_comm]
      exact (B.penalty_le176 k _).trans hc
    exact ⟨hp.trans (le_add_of_nonneg_right hpa.le),
      ((B.term_le176 k _).trans hc).trans (le_add_of_nonneg_left hpc.le)⟩
  obtain ⟨p,φ,hφ,hp,hev⟩ := compact_eval176 q w z C hw (he.mono (fun _ hk => hk.1))
    (Eventually.of_forall (fun k => B.vector176_eval k (w k)))
  exact ⟨p,⟨q,w,C,add_pos hpc hpa,fun k => ⟨hg k,B.vector176_eval k (w k),
    mass_lower178 (hg k) (B.vector176_eval k (w k))⟩,
    hw,he,φ,hφ,hp⟩,hev⟩

end Blocks

def PointData176 (W : Window) (z : ℂ) : Prop :=
  ∃ L, Allowed L ∧ (W L).Witness176 z

theorem Window.pointData176 {W : Window} (ht : W.Transfer176)
    {z : ℂ} (hz : Interior176 z) : PointData176 W z := by
  obtain ⟨L,hL,h⟩ := ht
  exact ⟨L,hL,(W L).witness176_of_pass h hz⟩

end UniversalRHTransfer
end
