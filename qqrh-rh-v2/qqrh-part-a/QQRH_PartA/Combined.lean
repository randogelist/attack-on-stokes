import New.Data.DataExist
import New.Endgame.LongForms

/- Arithmetic adapted from the compact GRH source by Levent Alpöge with Claude.
   Copyright 2026 Anthropic, PBC. Apache 2.0. See the bundled LICENSE and NOTICE.
   This edition makes the arithmetic lemmas private and specializes the criterion. -/
namespace QQRHPrimeRootArithmetic.PartA
section
open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- The main inequality for admissible data D: m·rem ≤ (log b)²·𝓑, where rem is the remainder
`Data.remainder` and 𝓑 = f·a·(log b)³ is `Data.budget`.

The inequality (⋆): upper bound for weighted non-split primes. -/
private lemma star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  D.exists_family_covolumeSq_le.elim fun n ⟨y, i, big, ⟨δ, index, I⟩, short⟩ ↦ by
  have d0 : (0 : ℝ) < D.rowDim := mod_cast D.finrank_rows_ne_zero.pos
  -- `d` is the dimension, `L = f a log⁴ b` the unit of error, `exp h` the bound per form
  set d := (D.rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  have crude : -h ≤ D.b ^ 2 * D.x ^ 99 := by
    grw [def_h, ← abs_mainHeight_add_remainder_le, ← neg_le_abs, ← le_abs_self,
      ← (HasLogBound.pos D : 0 < L)]
    simp
  have both : d * (D.mainHeight - 3 * L) ≤ d * (D.mainHeight - D.m * D.remainder + L + 4 *
    D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget) := calc
    _ ≤ d * h + (d - n) * -h + 2 * δ := (integral_forms_long i big I short).trans_eq (by ring)
                    -- the missing dimensions are a share `4 / b²`, and the index is small
    _ ≤ d * h + 4 / D.b ^ 2 * d * (D.b ^ 2 * D.x ^ 99) + 2 *
      (5 * d * log (1 + D.b ^ 2) * D.budget) := by
      grw [crude, index, show d - n ≤ 4 / D.b ^ 2 * d by linarith]
      exact sub_nonneg.2 (mod_cast Fintype.card_fin n ▸ i.fintype_card_le_finrank : (n : ℝ) ≤
        D.rowDim)
    _ = _ := by rw [def_h]; field [exp_ne_zero]
  -- divide by `d`; `h_main` cancels
  calc D.m * D.remainder ≤ 4 * L + 4 * D.x ^ 99 + 10 * log (1 + D.b ^ 2) * D.budget := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound

/-- One-sided bound: for parameters N₀, d as in `Parameters` and 0 < ε < 1/100, the remainder
R_{N₀}(x) (`primeError`) is at most x^{8ε − 1/2} for all large x. -/
private lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P), tendsto_log_atTop.const_mul_atTop (r := 1e6) (by bound)
    ((isPolar_primeError PrimeSevenModEight.mod_eight (P.coprime_N₁_d
    0).coprime_mul_right).exists_window_sub_mul_le (isPolar_primeError PrimeSevenModEight.mod_eight
    P.d.coprime_one_left))] with x ⟨D, _, _, l, e, H'⟩ W
  subst x; simp only [log_exp, Set.mem_preimage, ← exp_mul] at *
  obtain := D.hasLogLower_of_le H', D.scale
  -- move `log x₁` to a point `u` of the window where `R_{N₀} - (#tops / #thick) R₁ ≤ x ^ (-10⁶)`
  obtain ⟨u, ⟨a, b⟩, w⟩ := W (towerDeg D.s / #D.thick) ⟨by bound, D.le_of_hasLogBound⟩
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  have := D'.hasLogLower_of_le H'
  calc primeError P.d P.N₀ D.x = D'.m * D'.remainder / D'.m / D'.a / #D.thick + (primeError P.d P.N₀
      D'.x₁ - towerDeg D.s / #D.thick * primeError P.d 1 D'.x₁) := by simp [remainder_eq, tops,
      card_placeClass_eq, field, HasLogBound.pos D', ne_of_gt]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick + exp
      (-(1e6 * D.logX)) := by grw [star_inequality, w]
    -- the first term is `f log⁵ b / (m #thick) ≤ φ(N₀) log⁶ b / √x`, and `log b = x ^ ε`
    _ ≤ _ := D'.le_of_hasLogBound (by grind)
end

open DirichletCharacter Complex
set_option autoImplicit false

/-- Specialize the one-sided criterion at modulus 18480, as in RHCriterion. -/
private theorem zero_re_le_half {s : ℂ} (hz : riemannZeta s = 0) (hs1 : s ≠ 1) :
    s.re ≤ 1 / 2 := by
  apply le_of_not_gt
  intro hs
  obtain ⟨ε, hε, hmin⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 100)
    (show 0 < (s.re - 1 / 2) / 8 by linarith only [hs]))
  obtain ⟨ht, hgap⟩ := lt_min_iff.mp hmin
  have hu : IsUnit (9239 : ZMod 18480) :=
    .of_mul_eq_one (9239 : ZMod 18480) (show (9239 * 9239 : Fin 18480) = 1 from Fin.ext rfl)
  have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
    rw [entireL, if_pos rfl, LFunctionTrivChar₁, Function.update_of_ne hs1]
    simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]
  refine entireL_ne_zero_of_primeError_le (β := 8 * ε + (2 : ℝ)⁻¹) (by linarith only [hε])
    hu (fun d hd ↦ ?_) s (by linarith only [hgap]) (1 : DirichletCharacter ℂ 18480) hinduced
  change (d.1 : ZMod 18480) = 9239 at hd
  let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, by
    simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_add,
      Nat.cast_two, Nat.cast_one, hd]
    change (2 * (9239 + 1) : Fin 18480) = 0 ∧ (9239 + 1 : Fin 18480) ≠ 0
    exact ⟨Fin.ext rfl, fun h => Nat.succ_ne_zero 9239 (congrArg Fin.val h)⟩⟩
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    eventually_primeError_le_rpow P (ε := ε) ⟨by positivity, ht⟩⟩

theorem partAB : _root_.RiemannHypothesis := by
  intro s hz htriv hsOne
  refine le_antisymm (zero_re_le_half hz hsOne) ?_
  have hs0 : s ≠ 0 := ne_of_apply_ne riemannZeta (by norm_num [hz, riemannZeta_zero])
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at hz
  rcases hz with hcomp | ⟨_ | n, hn⟩
  · have hreflect : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
        completedRiemannZeta_one_sub, hcomp, zero_div]
    have hl := zero_re_le_half hreflect (fun he => hs0 (sub_eq_self.mp he))
    rw [Complex.sub_re, Complex.one_re] at hl
    linarith only [hl]
  · exact (hs0 (by simpa using hn)).elim
  · exact (htriv ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩).elim

end QQRHPrimeRootArithmetic.PartA

#check QQRHPrimeRootArithmetic.PartA.partAB
#print axioms QQRHPrimeRootArithmetic.PartA.partAB
