import OZDI_asym.NumericalDensity.Cost
import OZDI_asym.NumericalDensity.Chart
import OZDI_asym.NumericalDensity.Overlap
import OZDI_asym.NumericalDensity.Scale
import OZDI_asym.NumericalDensity.Tail
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.LiminfLimsup

/-!
# Window certificates for the numerical singleton

The only external arithmetic hypothesis is the existence of enough
low-cost certificates at the stated scale. Each certificate need cover
only half of its window. No unrestricted independence assertion occurs
as a field of the certificate.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

open Filter

def lengthAt (N : ℕ) : ℕ :=
  ⌊Real.log N / (10 * Real.log (Real.log N))⌋₊

def sites (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter
    (fun r : ℕ => Transcendental ℚ (riemannZeta ((2 * r + 3 : ℕ) : ℂ)))

theorem mem_sites (N r : ℕ) :
    r ∈ sites N ↔ (1 ≤ r ∧ r ≤ N) ∧
      Transcendental ℚ (riemannZeta ((2 * r + 3 : ℕ) : ℂ)) := by
  classical
  simp only [sites, Finset.mem_filter, Finset.mem_Icc]

def baseValues {u L : ℕ} (r : ℕ) (base : Fin u → Fin L) (i : Fin u) : ℂ :=
  riemannZeta ((2 * (r + (base i).val) + 3 : ℕ) : ℂ) - 1

/-- The parameter u counts selected base variables in this window.
The common denominator and all matrix numerators obey the same degree
and coefficient bounds. No maximality of the independent base is needed. -/
structure Window (N L r : ℕ) where
  u : ℕ
  e : ℕ
  D : ℕ
  H : ℝ
  dim_le : u ≤ L
  degree_pos : 1 ≤ e
  rank_pos : 1 ≤ D
  height_pos : 1 ≤ H
  base : Fin u → Fin L
  chart : Chart (baseValues r base)
  denominator : Form u
  denom_ne : atBase (baseValues r base) denominator ≠ 0
  denom_fits : Fits e H denominator
  offsets : Finset ℕ
  inside : offsets ⊆ Finset.range L
  half : L ≤ 2 * offsets.card
  pencil : ∀ j ∈ offsets, Pencil (baseValues r base) denominator e D H
    (riemannZeta ((2 * (r + j) + 3 : ℕ) : ℂ) - 1)
  cheap : Real.log (paperCost N L u e D H) ≤
    (3 / 2 : ℝ) * Real.log (4 / 3) * L

/-- Fixed ρ, with starts restricted to the same prefix at every scale. -/
def WindowInput (ρ : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    ∃ S : Finset ℕ, ρ * (N : ℝ) ≤ (S.card : ℝ) ∧
      ∀ r ∈ S, 1 ≤ r ∧ (N : ℝ) / Real.log N ≤ (r : ℝ) ∧
        r + lengthAt N ≤ N + 1 ∧ Nonempty (Window N (lengthAt N) r)

private theorem small_factor {d k : ℕ} {H : ℝ} (hd : 1 ≤ d) (hH : 1 ≤ H)
    (h : Real.log (((d : ℝ) * (2 * H)) ^ d) < (k : ℝ) * Real.log 4) :
    (1 / 4 : ℝ) ^ k * ((d : ℝ) * (2 * H)) ^ d < 1 := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hdet : 0 < ((d : ℝ) * (2 * H)) ^ d := by positivity
  have hfour : 0 < (4 : ℝ) ^ k := by positivity
  have hpow : ((d : ℝ) * (2 * H)) ^ d < (4 : ℝ) ^ k := by
    apply (Real.log_lt_log_iff hdet hfour).mp
    rw [Real.log_pow (4 : ℝ) k]
    exact h
  rw [div_pow, one_pow, one_div]
  exact (inv_mul_lt_one₀ hfour).mpr hpow

/-- Local arithmetic step. The matrix bound and the Dirichlet bound
are compared at the same numerical index k. -/
private theorem covered_site {k d : ℕ} {H : ℝ} {M : CoeffModel}
    (c : Coordinate M d H (riemannZeta ((2 * k + 3 : ℕ) : ℂ) - 1))
    (hd : 1 ≤ d) (hH : 1 ≤ H)
    (hlog : Real.log (((d : ℝ) * (2 * H)) ^ d) < (k : ℝ) * Real.log 4) :
    Transcendental ℚ (riemannZeta ((2 * k + 3 : ℕ) : ℂ)) := by
  intro halg
  have hx : IsAlgebraic ℚ (riemannZeta ((2 * k + 3 : ℕ) : ℂ) - 1) :=
    (halg.isIntegral.sub (isIntegral_one : IsIntegral ℚ (1 : ℂ))).isAlgebraic
  have hz := (zeta_center_bound k).2
  have ht : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hfac : 0 ≤ ((d : ℝ) * (2 * H)) ^ d :=
    pow_nonneg (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hH0)) d
  have hlo := c.separation hH0 (hz.trans ht) hx
  have hhi := mul_le_mul_of_nonneg_right hz hfac
  exact (not_lt_of_ge (hlo.trans hhi)) (small_factor hd hH hlog)

private theorem covers_half {N L r : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hr : 1 ≤ r) (hend : r + L ≤ N + 1)
    (hscale : Real.exp ((3 / 2 : ℝ) * Real.log (4 / 3) * L) * (1 + Real.sqrt N) <
      (r : ℝ) * Real.log 4) (w : Window N L r) :
    L ≤ 2 * ((Finset.range L).filter (fun j => r + j ∈ sites N)).card := by
  have hc : paperCost N L w.u w.e w.D w.H ≤
      Real.exp ((3 / 2 : ℝ) * Real.log (4 / 3) * L) := by
    have hp := paperCost_pos (u := w.u) hN hL w.degree_pos w.rank_pos w.height_pos
    exact (Real.log_le_iff_le_exp hp).mp w.cheap
  have hlog := (log_det_le_cost (u := w.u) hN hL w.degree_pos w.rank_pos w.height_pos).trans_lt
    ((mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 + Real.sqrt N)).trans_lt hscale)
  refine w.half.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro j hj
  have hj' := w.inside hj
  have hjL := Finset.mem_range.mp hj'
  refine Finset.mem_filter.mpr ⟨hj', (mem_sites N (r + j)).mpr ⟨⟨by omega, by omega⟩, ?_⟩⟩
  have c := (w.pencil j hj).coordinate w.chart w.denom_ne w.denom_fits
  refine covered_site (k := r + j) c w.rank_pos w.height_pos ?_
  exact hlog.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_add_right r j) : (r : ℝ) ≤ ((r + j : ℕ) : ℝ))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)))

theorem eventual_half {ρ : ℝ} (h : WindowInput ρ) :
    ∀ᶠ N : ℕ in atTop, ρ / 2 ≤ ((sites N).card : ℝ) / N := by
  filter_upwards [h, eventual_length_ratio, eventual_scale, eventually_gt_atTop (0 : ℕ)]
    with N hwin hratio hs hN
  obtain ⟨S, hS, hcert⟩ := hwin
  have hL : 0 < lengthAt N := Nat.floor_pos.mpr hratio
  have hlen : (lengthAt N : ℝ) ≤ Real.log N / (10 * Real.log (Real.log N)) :=
    Nat.floor_le (zero_le_one.trans hratio)
  have hcount : S.card ≤ 2 * (sites N).card := by
    refine half_count (sites N) S (lengthAt N) hL ?_
    intro r hr
    obtain ⟨hr1, hstart, hend, ⟨w⟩⟩ := hcert r hr
    exact covers_half hN hL hr1 hend (hs _ _ hL hlen hstart) w
  have hreal : (S.card : ℝ) ≤ 2 * ((sites N).card : ℝ) := by
    exact_mod_cast hcount
  apply (le_div_iff₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mpr
  linarith only [hS, hreal]

theorem fraction_le_one (N : ℕ) : ((sites N).card : ℝ) / N ≤ 1 := by
  have hb : (sites N).card ≤ N := by
    have hsub : sites N ⊆ Finset.Icc 1 N := fun r hr => Finset.mem_Icc.mpr ((mem_sites N r).mp hr).1
    simpa using Finset.card_le_card hsub
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hb) (Nat.cast_nonneg _)

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
