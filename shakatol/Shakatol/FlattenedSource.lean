/-
SHAKATOL — flattened project source

Target declaration: Shakatol.SHAKATOL
Repository: randogelist/attack-on-stokes
Tested original source revision: e3c733dd34e380585c8008f0cef9b96dbc36b152
Package: shakatol
Toolchain: leanprover/lean4:v4.33.0
Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d

Project modules appear in dependency order. Their imports are consolidated
at the top. Each original module body is enclosed in its own unnamed
section to preserve file-local options, openings and notation. The public
declaration names are retained. The private declaration is local to this
flattened module, which gives it a new internal kernel name.

The original source modules passed their native work check. This flattened
representation has only been checked against source. Mathlib and Lean
remain external dependencies.

Vendored external-pi author notices and original license are retained.
Vendored source: randogelist/zetahyperbolic-axiom at
b56c8102d25b931a601992c93bf30b19cc7ee103.
-/


import Mathlib
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.IsIntegral


/-
Original shakatol/LeanPaper/ExternalPi/LICENSE

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- BEGIN SOURCE LeanPaper/ExternalPi/ETranscendental.lean
section
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# Transcendence of `e` — chipping the Lindemann–Weierstrass wall

This file attacks **Hermite's 1873 theorem** that `e = Real.exp 1` is transcendental
over `ℚ`, building directly on the *analytic* part of Lindemann–Weierstrass already
in mathlib:

  `LindemannWeierstrass.exp_polynomial_approx`
  (`Mathlib/NumberTheory/Transcendental/Lindemann/AnalyticalPart.lean`).

Transcendence of `e` is the **accessible frontier** of the Lindemann–Weierstrass
wall cited by `HermiteLindemann.hermite_lindemann`: it needs *no* symmetric-function
machinery, because the relevant polynomial `∏_{k=1}^m (X - k)` already has its roots
at the ordinary integers `1,…,m`. (The full `hermite_lindemann` for `π` additionally
needs symmetric functions over the Galois conjugates of `iπ` — the genuinely missing
mathlib infrastructure. Transcendence of `e` is exactly the `α = 1` instance of
`hermite_lindemann` and the natural first prerequisite to discharge.)

## Status — COMPLETE, fully axiom-clean

`e_transcendental : Transcendental ℚ (Real.exp 1)` is **proved end-to-end**;
`#print axioms` = `[propext, Classical.choice, Quot.sound]` (no `sorry`, no custom
axiom). This *discharges* the `α = 1` instance of `HermiteLindemann.hermite_lindemann`.

* `exists_intPoly_aeval_eq_zero` — the algebraic reduction (denominator-clearing via
  `IsFractionRing` + factor out the `X`-power using `e ≠ 0`).
* `tendsto_const_mul_pow_div_factorial`, `exists_prime_smallness`,
  `hermitePoly_eval_zero_ne`, `hermitePoly_aroots` — analytic decay + prime selection
  (roadmap step 2) and the Hermite polynomial's value/roots data (roadmap step 1).
* `no_intPoly_aeval_eq_zero` — the full Hermite assembly (roadmap step 3): the integer
  `N`, its `‖(N:ℂ)‖ < 1` bound, and `mod p` nonvanishing.
* `e_transcendental` — the headline.

The remaining frontier (general `hermite_lindemann`, hence `π`) needs symmetric
functions over the Galois conjugates of the algebraic exponents — the conjugate-product
extension of this same `exp_polynomial_approx` assembly. See `PENDING_WORK.md`.

## The Hermite assembly (roadmap for `no_intPoly_aeval_eq_zero`)

Let `q : ℤ[X]`, `q.coeff 0 ≠ 0`, and suppose `aeval e q = 0`, i.e.
`∑_{k=0}^{m} a_k e^k = 0` with `a_k = q.coeff k`, `a_0 ≠ 0`, `m = q.natDegree`.

1. Set `f = ∏_{k=1}^{m} (X - C k) : ℤ[X]`, with `f.eval 0 = (-1)^m m! ≠ 0` and
   complex roots exactly `{1,…,m}`. Apply `exp_polynomial_approx f` to get `c`.
2. For a prime `p` with `p > (f.eval 0).natAbs`, `p > |a_0|`, and
   `(∑_{k}|a_k|) · c^p/(p-1)! < 1`, obtain `n` (`p ∤ n`) and `gp : ℤ[X]` with, for
   each `k ∈ {1,…,m}`:  `‖n·e^k - p·gp(k)‖ ≤ c^p/(p-1)!`.
3. Multiply `∑ a_k e^k = 0` by `n`; replace `n·e^k = p·gp(k) + ε_k`. The integer
   `N := a_0·n + p·∑_{k=1}^m a_k·gp(k)` satisfies `‖(N:ℂ)‖ ≤ (∑|a_k|)·c^p/(p-1)! < 1`,
   so `N = 0`; but `N ≡ a_0·n (mod p)` with `p ∤ a_0·n`, so `N ≠ 0`. Contradiction.
-/

open Polynomial Filter Finset
open scoped Nat Topology

namespace LeanFormalizations.Transcendence

/-- **Algebraic reduction (proved).** If `e = Real.exp 1` is algebraic over `ℚ`, there
is a nonzero *integer* polynomial annihilating `e` whose **constant term is nonzero**.

Two steps: (i) `e` algebraic over `ℚ` ⟹ algebraic over `ℤ` (clearing denominators via
`IsFractionRing.isAlgebraic_iff`); (ii) factor out the largest power of `X` from the
integer annihilator (`exists_eq_pow_rootMultiplicity_mul_and_not_dvd` at `0`) — the
cofactor `q` has `q.coeff 0 ≠ 0` and still annihilates `e` because `e ≠ 0`. -/
theorem exists_intPoly_aeval_eq_zero (h : IsAlgebraic ℚ (Real.exp 1)) :
    ∃ q : ℤ[X], q.coeff 0 ≠ 0 ∧ aeval (Real.exp 1) q = 0 := by
  have hz : IsAlgebraic ℤ (Real.exp 1) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h
  obtain ⟨p, hp0, hp⟩ := hz
  obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 (0 : ℤ)
  rw [map_zero, sub_zero] at hq_eq hq_ndvd
  have hcoeff : q.coeff 0 ≠ 0 := fun hc => hq_ndvd (X_dvd_iff.mpr hc)
  refine ⟨q, hcoeff, ?_⟩
  have hpow : aeval (Real.exp 1) p
      = (Real.exp 1) ^ (p.rootMultiplicity 0) * aeval (Real.exp 1) q := by
    conv_lhs => rw [hq_eq]
    rw [map_mul, map_pow, aeval_X]
  rw [hpow] at hp
  rcases mul_eq_zero.mp hp with h1 | h2
  · exact absurd h1 (pow_ne_zero _ (Real.exp_ne_zero 1))
  · exact h2

/-! ### Infrastructure for the analytic crux (proved, axiom-clean)

Three portable building blocks for the Hermite assembly: the analytic limit
`B·c^p/(p-1)! → 0`, the prime-selection corollary it yields (step 2 of the roadmap),
and that the Hermite polynomial `∏_{k=1}^m (X − k)` has nonzero value at `0` (step 1,
the hypothesis `exp_polynomial_approx` requires). -/

/-- `B · c^p / (p-1)! → 0` as `p → ∞`: the analytic decay driving Hermite's bound.
Reindex `tendsto_pow_div_factorial_atTop` (`c^n/n! → 0`) by `p ↦ p-1`. -/
theorem tendsto_const_mul_pow_div_factorial (c B : ℝ) :
    Tendsto (fun p : ℕ => B * (c ^ p / (p - 1)!)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => c ^ n / n ! : ℕ → ℝ) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop c
  have h1 : Tendsto (fun j : ℕ => c ^ (j + 1) / j ! : ℕ → ℝ) atTop (𝓝 0) := by
    have : Tendsto (fun j : ℕ => c * (c ^ j / j !) : ℕ → ℝ) atTop (𝓝 (c * 0)) := h0.const_mul c
    rw [mul_zero] at this
    refine this.congr (fun j => ?_); rw [pow_succ]; ring
  have h2 : Tendsto (fun p : ℕ => c ^ p / (p - 1)! : ℕ → ℝ) atTop (𝓝 0) := by
    refine (h1.comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p hp
    simp only [Function.comp_apply]; rw [Nat.sub_add_cancel hp]
  have := h2.const_mul B; rw [mul_zero] at this; exact this

/-- **Prime selection** (roadmap step 2): a prime `p` exceeding any bound `M` with the
Hermite smallness `B · c^p/(p-1)! < 1`. From the decay above + infinitude of primes. -/
theorem exists_prime_smallness (c B : ℝ) (M : ℕ) :
    ∃ p : ℕ, p.Prime ∧ M < p ∧ B * (c ^ p / (p - 1)!) < 1 := by
  have hev : ∀ᶠ p : ℕ in atTop, B * (c ^ p / (p - 1)!) < 1 :=
    (tendsto_const_mul_pow_div_factorial c B).eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N (M + 1))
  exact ⟨p, hp_prime,
    lt_of_lt_of_le (Nat.lt_succ_self M) (le_trans (le_max_right _ _) hp_ge),
    hN p (le_trans (le_max_left _ _) hp_ge)⟩

/-- **The Hermite polynomial value at 0** (roadmap step 1): `∏_{k=1}^m (X − k)` does not
vanish at `0`, so `exp_polynomial_approx` applies to it. -/
theorem hermitePoly_eval_zero_ne (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (X - C (k : ℤ))).eval 0 ≠ 0 := by
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
  rw [eval_sub, eval_X, eval_C]
  simp only [Finset.mem_Icc] at hk
  have : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hk.1)
  simpa using this

/-- **The Hermite polynomial's complex roots** (roadmap step 1): the roots of
`∏_{k=1}^m (X − k)` over `ℂ` are exactly the integers `1,…,m` (as a multiset, each
with multiplicity one). Lets the per-root bound from `exp_polynomial_approx` be
re-summed over `k = 1,…,m`. -/
theorem hermitePoly_aroots (m : ℕ) :
    (∏ k ∈ Finset.Icc 1 m, (X - C (k : ℤ))).aroots ℂ
      = (Finset.Icc 1 m).val.map (fun k : ℕ => (k : ℂ)) := by
  rw [Polynomial.aroots_def, Polynomial.map_prod]
  have hcongr : ∀ k ∈ Finset.Icc 1 m,
      (X - C (k : ℤ)).map (algebraMap ℤ ℂ) = X - C ((k : ℕ) : ℂ) := by intro k _; simp
  rw [Finset.prod_congr rfl hcongr, Finset.prod_eq_multiset_prod]
  have key := roots_multiset_prod_X_sub_C ((Finset.Icc 1 m).val.map (fun k : ℕ => (k : ℂ)))
  rw [Multiset.map_map] at key
  exact key

/-- **Hermite's contradiction** (proved). No nonzero integer polynomial with nonzero
constant term annihilates `e`.

The assembly of `LindemannWeierstrass.exp_polynomial_approx` into a nonzero integer of
absolute value `< 1`: build the integer `N := a₀·n + p·∑ aₖ·gp(k)`; the analytic
estimates (re-summed over `hermitePoly_aroots`) give `‖(N:ℂ)‖ ≤ B·c^p/(p-1)! < 1` so
`N = 0`, while `N ≡ a₀·n (mod p)` with `p ∤ a₀·n` gives `N ≠ 0` — contradiction. -/
theorem no_intPoly_aeval_eq_zero (q : ℤ[X]) (hq0 : q.coeff 0 ≠ 0) :
    aeval (Real.exp 1) q ≠ 0 := by
  intro hrel
  set m := q.natDegree with hm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- `q` is a nonzero constant: `aeval e q = q.coeff 0 ≠ 0`.
    rw [aeval_eq_sum_range, ← hm, hm0] at hrel
    simp only [zero_add, range_one, sum_singleton, pow_zero, zsmul_eq_mul, mul_one] at hrel
    exact hq0 (by exact_mod_cast hrel)
  -- The Hermite polynomial `f = ∏_{k=1}^m (X - k)` and its approximation data.
  set f : ℤ[X] := ∏ k ∈ Finset.Icc 1 m, (X - C (k : ℤ)) with hfdef
  have hf0 : f.eval 0 ≠ 0 := hermitePoly_eval_zero_ne m
  set a₀ : ℤ := q.coeff 0 with ha0
  set B : ℝ := ∑ k ∈ Finset.Icc 1 m, (|q.coeff k| : ℝ) with hB
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  obtain ⟨p, hp_prime, hp_gt, hp_small⟩ :=
    exists_prime_smallness c B (max (f.eval 0).natAbs a₀.natAbs)
  have hp_f : (f.eval 0).natAbs < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_a0 : a₀.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  obtain ⟨n, hpn, gp, hgp_deg, hgp_bound⟩ := hc p hp_f hp_prime
  -- Per-root estimate re-expressed over `k = 1,…,m` (via `hermitePoly_aroots`).
  have hbound : ∀ k ∈ Finset.Icc 1 m,
      ‖(n : ℂ) * Complex.exp k - (p : ℂ) * aeval ((k : ℕ) : ℂ) gp‖ ≤ c ^ p / (p - 1)! := by
    intro k hk
    have hroot : ((k : ℕ) : ℂ) ∈ f.aroots ℂ := by
      rw [hfdef, hermitePoly_aroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hk)
    have hb := hgp_bound hroot
    rwa [zsmul_eq_mul, nsmul_eq_mul] at hb
  -- The annihilating relation, transported to `ℂ` and split off the `k = 0` term.
  have hcrel : ∑ k ∈ range (m + 1), (q.coeff k : ℂ) * Complex.exp k = 0 := by
    have hbridge : ∀ k : ℕ, Complex.exp (k : ℂ) = ((Real.exp 1 : ℝ) : ℂ) ^ k := by
      intro k; rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]; norm_num
    have hreal : ∑ k ∈ range (m + 1), (q.coeff k : ℝ) * (Real.exp 1) ^ k = 0 := by
      rw [← hrel, aeval_eq_sum_range, ← hm]
      exact Finset.sum_congr rfl (fun k _ => by rw [zsmul_eq_mul])
    have hcast : ((∑ k ∈ range (m + 1), (q.coeff k : ℝ) * (Real.exp 1) ^ k : ℝ) : ℂ) = 0 := by
      rw [hreal]; simp
    rw [Complex.ofReal_sum] at hcast
    rw [← hcast]
    exact Finset.sum_congr rfl (fun k _ => by rw [hbridge k]; push_cast; ring)
  have hsplit : (a₀ : ℂ) + ∑ k ∈ Icc 1 m, (q.coeff k : ℂ) * Complex.exp k = 0 := by
    rw [show range (m + 1) = insert 0 (Icc 1 m) from by
          ext x; simp only [mem_range, mem_insert, mem_Icc]; omega,
        Finset.sum_insert (by simp)] at hcrel
    simpa using hcrel
  -- The crucial integer `N := a₀·n + p·∑ aₖ·gp(k)`.
  set N : ℤ := a₀ * n + (p : ℤ) * ∑ k ∈ Finset.Icc 1 m, q.coeff k * gp.eval (k : ℤ) with hNdef
  have hNcast : (N : ℂ) =
      - ∑ k ∈ Finset.Icc 1 m,
          (q.coeff k : ℂ) * ((n : ℂ) * Complex.exp k - (p : ℂ) * aeval ((k : ℕ) : ℂ) gp) := by
    have haeval : ∀ k : ℕ, aeval ((k : ℕ) : ℂ) gp = ((gp.eval (k : ℤ) : ℤ) : ℂ) := by
      intro k
      have hh : ((k : ℕ) : ℂ) = algebraMap ℤ ℂ (k : ℤ) := by push_cast; ring
      rw [hh, aeval_algebraMap_apply]; simp [aeval_def]
    have e1 : ∀ k ∈ Icc 1 m,
        (q.coeff k : ℂ) * ((n : ℂ) * Complex.exp k - (p : ℂ) * aeval ((k : ℕ) : ℂ) gp)
        = (n : ℂ) * ((q.coeff k : ℂ) * Complex.exp k)
          - (p : ℂ) * ((q.coeff k : ℂ) * ((gp.eval (k : ℤ) : ℤ) : ℂ)) := by
      intro k _; rw [haeval k]; ring
    rw [hNdef, Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    push_cast
    rw [Finset.mul_sum]
    linear_combination (n : ℂ) * hsplit
  -- `‖N‖ < 1` (analytic bound) forces `N = 0`…
  have hNzero : N = 0 := by
    have hnorm : ‖(N : ℂ)‖ < 1 := by
      rw [hNcast, norm_neg]
      calc ‖∑ k ∈ Finset.Icc 1 m,
              (q.coeff k : ℂ) * ((n : ℂ) * Complex.exp k - (p : ℂ) * aeval ((k : ℕ) : ℂ) gp)‖
          ≤ ∑ k ∈ Finset.Icc 1 m,
              ‖(q.coeff k : ℂ) * ((n : ℂ) * Complex.exp k - (p : ℂ) * aeval ((k : ℕ) : ℂ) gp)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 m, (|q.coeff k| : ℝ) * (c ^ p / (p - 1)!) := by
            apply Finset.sum_le_sum
            intro k hk
            rw [norm_mul, Complex.norm_intCast]
            exact mul_le_mul_of_nonneg_left (hbound k hk) (by positivity)
        _ = B * (c ^ p / (p - 1)!) := by rw [hB, Finset.sum_mul]
        _ < 1 := hp_small
    rw [Complex.norm_intCast] at hnorm
    have hN1 : |N| < 1 := by exact_mod_cast hnorm
    exact Int.abs_lt_one_iff.mp hN1
  -- …while `p ∤ N` (since `N ≡ a₀·n (mod p)`, `p ∤ a₀·n`) forces `N ≠ 0`. Contradiction.
  have hNne : N ≠ 0 := by
    have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hpa0 : ¬ (p : ℤ) ∣ a₀ := by
      intro hd
      have hpos : 0 < |a₀| := abs_pos.mpr hq0
      have hle : (p : ℤ) ≤ |a₀| := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hd)
      rw [Int.abs_eq_natAbs] at hle
      omega
    have hdvd_prod : ¬ (p : ℤ) ∣ a₀ * n := fun h => (hp_prime_int.dvd_mul.mp h).elim hpa0 hpn
    intro hN0
    apply hdvd_prod
    have he : a₀ * n = -((p : ℤ) * ∑ k ∈ Finset.Icc 1 m, q.coeff k * gp.eval (k : ℤ)) := by
      rw [hNdef] at hN0; linarith [hN0]
    rw [he]
    exact (Dvd.intro _ rfl).neg_right
  exact hNne hNzero

/-- **Transcendence of `e`** over `ℚ` (Hermite, 1873) — fully machine-checked.
`#print axioms` = `[propext, Classical.choice, Quot.sound]`. -/
theorem e_transcendental : Transcendental ℚ (Real.exp 1) := by
  intro h
  obtain ⟨q, hq0, hq⟩ := exists_intPoly_aeval_eq_zero h
  exact no_intPoly_aeval_eq_zero q hq0 hq

/-- **`eⁿ` is transcendental** over `ℚ` for every `n ≥ 1` — the positive-integer case of
Hermite–Lindemann, a corollary of `e_transcendental` (`eⁿ = (Real.exp 1)ⁿ` and a power of
a transcendental is transcendental). Discharges the integer-exponent instances of
`HermiteLindemann.hermite_lindemann`. -/
theorem transcendental_exp_nat (n : ℕ) (hn : n ≠ 0) : Transcendental ℚ (Real.exp n) := by
  have h := e_transcendental.pow (n := n) (Nat.pos_of_ne_zero hn)
  rwa [← Real.exp_nat_mul, mul_one] at h

/-- **`eᵃ` is transcendental** over `ℚ` for every nonzero integer `a`. For `a < 0`,
`eᵃ = (e^{-a})⁻¹` and transcendence is preserved by inversion (`IsAlgebraic.inv_iff`). -/
theorem transcendental_exp_int (a : ℤ) (ha : a ≠ 0) : Transcendental ℚ (Real.exp a) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hpos' : ((-a).toNat) ≠ 0 := by omega
    have key : Transcendental ℚ (Real.exp ((-a).toNat : ℕ)) := transcendental_exp_nat _ hpos'
    have hcast : ((((-a).toNat) : ℕ) : ℝ) = ((-a : ℤ) : ℝ) := by
      have : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast] at key
    have heq : Real.exp (a : ℝ) = (Real.exp ((-a : ℤ) : ℝ))⁻¹ := by rw [← Real.exp_neg]; norm_num
    rw [Transcendental, heq, IsAlgebraic.inv_iff]; exact key
  · have hpos' : (a.toNat) ≠ 0 := by omega
    have key : Transcendental ℚ (Real.exp ((a.toNat) : ℕ)) := transcendental_exp_nat _ hpos'
    have hcast : (((a.toNat) : ℕ) : ℝ) = ((a : ℤ) : ℝ) := by
      have : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rwa [hcast] at key

/-- **`e^q` is transcendental** over `ℚ` for every nonzero rational `q` — the
rational-exponent case of Hermite–Lindemann, axiom-clean. If `e^q` were algebraic so
would `(e^q)^{q.den} = e^{q.num}` be, contradicting `transcendental_exp_int`. No
symmetric functions needed: this is pure field closure over `e_transcendental`. -/
theorem transcendental_exp_rat (q : ℚ) (hq : q ≠ 0) : Transcendental ℚ (Real.exp q) := by
  intro hAlg
  have hnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hexp : (q.den : ℝ) * (q : ℝ) = ((q.num : ℤ) : ℝ) := by rw [Rat.cast_def]; field_simp
  have hpow : (Real.exp (q : ℝ)) ^ (q.den) = Real.exp ((q.num : ℤ) : ℝ) := by
    rw [← Real.exp_nat_mul, hexp]
  have halg2 : IsAlgebraic ℚ (Real.exp ((q.num : ℤ) : ℝ)) := by rw [← hpow]; exact hAlg.pow _
  exact (transcendental_exp_int q.num hnum) halg2

end LeanFormalizations.Transcendence

end
-- END SOURCE LeanPaper/ExternalPi/ETranscendental.lean

-- BEGIN SOURCE LeanPaper/ExternalPi/PiLindemann.lean
section
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# π-transcendence: the conjugate-product reduction (algebraic part)

> **Status: complete.** Every ingredient described below as "remaining" or "still open here" was
> subsequently discharged. `PiTranscendental.lean` assembles them into the unconditional
> `transcendental_pi_axiomClean : Transcendental ℚ Real.pi`, axiom-clean. The wording in this
> file is scoped to *this module's own* contents, which is the intermediate layer.

This file develops the **algebraic part** of Lindemann's π-transcendence proof — the
piece that `ETranscendental.lean` did *not* need (because the Hermite polynomial there
has integer roots `1,…,m`). For `π` the exponents are the Galois conjugates of `iπ`, so
the integer-`N`/mod-`p` assembly must run over a *symmetric* family of algebraic roots.

## The classical reduction (Lindemann 1882)

Suppose `π` is algebraic. Then `α := iπ` is algebraic and nonzero, with minimal
polynomial (scaled to `ℤ`) having complex roots `θ₁ = iπ, θ₂, …, θ_n` (the conjugate
set). Euler's identity gives `e^{θ₁} = e^{iπ} = -1`, so the product

  `∏_{k=1}^n (1 + e^{θ_k}) = 0`   (its `k = 1` factor vanishes).

Expanding the product over subsets `t ⊆ {1,…,n}` (`prod_one_add_exp_eq_sum_subsetSum`):

  `∑_{t ⊆ [n]} e^{σ_t} = 0,    σ_t := ∑_{k ∈ t} θ_k.`

Separating the subsets with `σ_t = 0` (there are `K ≥ 1` of them — at least the empty
set) from those with `σ_t ≠ 0` (`sum_subsetSum_split`) yields

  `K + ∑_{t : σ_t ≠ 0} e^{σ_t} = 0,    K = #{t : σ_t = 0} ≥ 1.`               (★)

The **two remaining ingredients** (the genuine algebraic part, still open here):

* **(Integrality of the conjugate polynomial).** The multiset `{σ_t : σ_t ≠ 0}` is
  invariant under the Galois action permuting the `θ_k`, so `F(X) = ∏_t (X − σ_t)` has
  *rational* coefficients; scaling by a power of the leading coefficient makes
  `F ∈ ℤ[X]` with `F(0) ≠ 0`. (Provable via `MvPolynomial`'s fundamental theorem of
  symmetric polynomials + Vieta, with no explicit Galois theory.)
* **(Analytic assembly over `F`'s roots).** Feed `F` to
  `LindemannWeierstrass.exp_polynomial_approx`, and re-run the integer-`N`/mod-`p`
  contradiction of `ETranscendental.no_intPoly_aeval_eq_zero` — but now the per-root
  contributions are summed *symmetrically* over the roots of `F`. The new analytic input
  is that `∑_{r ∈ F.aroots ℂ} aeval r gp ∈ ℤ` for `gp ∈ ℤ[X]` (power sums of the roots
  of a monic integer polynomial are integers); this `sum_aeval_roots_int` lemma is the
  one piece handed to Aristotle.

This file proves **(★)** — the combinatorial reduction — fully and axiom-clean. The two
ingredients above are the isolated remaining crux toward discharging `hermite_lindemann`
at `π` (equivalently, adopting mathlib PR #28013 on the next bump; see
`HermiteLindemann.lean`).
-/

open Polynomial Filter Finset
open scoped Nat Topology

namespace LeanFormalizations.Transcendence

/-- **Subset-sum expansion.** Over a finite index set `s`, the product `∏ (1 + e^{θ k})`
expands as the sum of `e^{σ_t}` (with `σ_t = ∑_{k ∈ t} θ k`) over all subsets `t ⊆ s`.

This is `Finset.prod_add` with `f = e^{θ·}`, `g = 1`, using `Complex.exp_sum` to turn
each subset-product `∏_{k ∈ t} e^{θ k}` into `e^{∑_{k ∈ t} θ k}`. -/
theorem prod_one_add_exp_eq_sum_subsetSum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (θ : ι → ℂ) :
    ∏ k ∈ s, (1 + Complex.exp (θ k))
      = ∑ t ∈ s.powerset, Complex.exp (∑ k ∈ t, θ k) := by
  have h := Finset.prod_add (fun k => Complex.exp (θ k)) (fun _ => (1 : ℂ)) s
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ k ∈ s, (1 + Complex.exp (θ k))) = ∏ k ∈ s, (Complex.exp (θ k) + 1) from
    Finset.prod_congr rfl (fun k _ => by ring)]
  rw [h]
  exact Finset.sum_congr rfl (fun t _ => (Complex.exp_sum t θ).symm)

/-- **Vanishing from one zero factor.** If some `θ k₀` (with `k₀ ∈ s`) satisfies
`e^{θ k₀} = -1` — as `θ k₀ = iπ` does, by Euler — then the whole subset-sum expansion
is `0`. This is the entry point of Lindemann's π argument. -/
theorem sum_subsetSum_exp_eq_zero_of_factor {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (θ : ι → ℂ) (k₀ : ι) (hk₀ : k₀ ∈ s) (hval : Complex.exp (θ k₀) = -1) :
    ∑ t ∈ s.powerset, Complex.exp (∑ k ∈ t, θ k) = 0 := by
  rw [← prod_one_add_exp_eq_sum_subsetSum]
  refine Finset.prod_eq_zero hk₀ ?_
  rw [hval]; ring

/-- **Zero/nonzero split.** The subset-sum expansion equals the integer count of subsets
with zero sum (each contributing `e^0 = 1`) plus the sum of `e^{σ_t}` over subsets with
nonzero sum. The count `#{t : σ_t = 0}` is `≥ 1` (the empty subset has sum `0`). -/
theorem sum_subsetSum_split {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ) :
    ∑ t ∈ s.powerset, Complex.exp (∑ k ∈ t, θ k)
      = ((s.powerset.filter (fun t => ∑ k ∈ t, θ k = 0)).card : ℂ)
        + ∑ t ∈ s.powerset.filter (fun t => ∑ k ∈ t, θ k ≠ 0),
            Complex.exp (∑ k ∈ t, θ k) := by
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset (fun t => ∑ k ∈ t, θ k = 0)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun t ht => by
        simp only [Finset.mem_filter] at ht; rw [ht.2, Complex.exp_zero])]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The empty subset always lies in the zero-sum family, so its cardinality is positive:
the constant `K` in `(★)` is a genuine positive integer. -/
theorem zeroSubsetSum_card_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ) :
    0 < (s.powerset.filter (fun t => ∑ k ∈ t, θ k = 0)).card := by
  refine Finset.card_pos.mpr ⟨∅, ?_⟩
  simp

/-- **(★) — the combinatorial reduction of π-transcendence.** If `e^{θ k₀} = -1` for some
`k₀ ∈ s`, then writing `K := #{t ⊆ s : σ_t = 0}` (a positive integer), the nonzero
subset-sums satisfy

  `(K : ℂ) + ∑_{t : σ_t ≠ 0} e^{σ_t} = 0`.

This is exactly the integer exp-relation that the analytic assembly (over the integer
polynomial whose roots are the nonzero `σ_t`) turns into a contradiction. Proved
axiom-clean; the remaining gap is the *integrality* of that conjugate polynomial. -/
theorem pi_exp_relation {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ)
    (k₀ : ι) (hk₀ : k₀ ∈ s) (hval : Complex.exp (θ k₀) = -1) :
    ((s.powerset.filter (fun t => ∑ k ∈ t, θ k = 0)).card : ℂ)
      + ∑ t ∈ s.powerset.filter (fun t => ∑ k ∈ t, θ k ≠ 0),
          Complex.exp (∑ k ∈ t, θ k) = 0 := by
  rw [← sum_subsetSum_split]
  exact sum_subsetSum_exp_eq_zero_of_factor s θ k₀ hk₀ hval

/-- **General analytic assembly** (the reusable analytic heart of Hermite–Lindemann for
*arbitrary* algebraic exponents — not just `e`'s integer ones). Writing `ℓ := F.leadingCoeff`,
no integer exp-relation

  `K + ∑_{r ∈ F.aroots ℂ} e^r = 0`   (`K` a positive integer)

can hold for `F : ℤ[X]` with nonzero constant term, **provided** the `ℓ`-scaled root-sums of
every integer polynomial `gp` are integers (`hsum` : `ℓ^m · ∑_r aeval r gp ∈ ℤ` whenever
`deg gp ≤ m`). This hypothesis is the *only* remaining algebraic input: it holds for **every**
`F : ℤ[X]` because `ℓ·r` is an algebraic integer for each root `r`, so symmetric functions of
the `ℓ·r` are integers (for monic `F`, `ℓ = 1` and it is `sum_aeval_roots_int`, handed to
Aristotle).

Proof: feed `F` to `LindemannWeierstrass.exp_polynomial_approx` (`gp.natDegree ≤ p·deg F − 1`,
so take `m = p·deg F`). Form the integer `N := ℓ^{p·deg F}·K·n + p·S` with
`S = ℓ^{p·deg F}·∑_r aeval r gp ∈ ℤ`. Then `(N:ℂ) = −∑_r ℓ^{p·deg F}(n·e^r − p·aeval r gp)`,
so `‖(N:ℂ)‖ ≤ (card roots)·(|ℓ|^{deg F}·c)^p/(p−1)! < 1` (pick the prime `p` large), giving
`N = 0`; while `N ≡ ℓ^{p·deg F}·K·n (mod p)` with `p ∤ ℓ·K·n` (`p` prime `> |ℓ|, K`), giving
`N ≠ 0` — contradiction. Generalizes `ETranscendental.no_intPoly_aeval_eq_zero` from the
integer roots `{1,…,m}` to an arbitrary `F.aroots ℂ`.

For the `π` reduction (★): `F` is the (in general non-monic) integer polynomial whose roots
are the nonzero subset-sums `σ_t` of the conjugates of `iπ`, and `K = #{t : σ_t = 0}`. The
only remaining gap is the *symmetric-function construction* of that conjugate polynomial
together with its `hsum`. -/
theorem no_intPoly_exp_relation
    (F : ℤ[X]) (hF0 : F.eval 0 ≠ 0)
    (hsum : ∀ (gp : ℤ[X]) (m : ℕ), gp.natDegree ≤ m → ∃ S : ℤ,
        (F.leadingCoeff : ℂ) ^ m * (((F.aroots ℂ).map (fun r => aeval r gp)).sum) = (S : ℂ))
    (K : ℤ) (hK : 0 < K)
    (hrel : (K : ℂ) + ((F.aroots ℂ).map (fun r => Complex.exp r)).sum = 0) :
    False := by
  classical
  set ℓ : ℤ := F.leadingCoeff with hℓ
  have hFne : F ≠ 0 := fun h => hF0 (by rw [h]; simp)
  have hℓne : ℓ ≠ 0 := by rw [hℓ]; exact Polynomial.leadingCoeff_ne_zero.mpr hFne
  set d : ℕ := F.natDegree with hd
  set rs := F.aroots ℂ with hrs
  set B : ℝ := (Multiset.card rs : ℝ) with hB
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx F hF0
  set cc : ℝ := (|ℓ| : ℝ) ^ d * c with hcc
  obtain ⟨p, hp_prime, hp_gt, hp_small⟩ :=
    exists_prime_smallness cc B (max (F.eval 0).natAbs (max K.natAbs ℓ.natAbs))
  have hp_F : (F.eval 0).natAbs < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_Kℓ : max K.natAbs ℓ.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hp_K : K.natAbs < p := lt_of_le_of_lt (le_max_left _ _) hp_Kℓ
  have hp_ℓ : ℓ.natAbs < p := lt_of_le_of_lt (le_max_right _ _) hp_Kℓ
  obtain ⟨n, hpn, gp, hgp_deg, hgp_bound⟩ := hc p hp_F hp_prime
  have hgp_m : gp.natDegree ≤ p * d := le_trans hgp_deg (Nat.sub_le _ _)
  obtain ⟨S, hS⟩ := hsum gp (p * d) hgp_m
  set N : ℤ := ℓ ^ (p * d) * K * n + (p : ℤ) * S with hNdef
  have gsub : ∀ (u : Multiset ℂ) (f g : ℂ → ℂ),
      (u.map (fun r => f r - g r)).sum = (u.map f).sum - (u.map g).sum := by
    intro u f g
    induction u using Multiset.induction with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  have hexp_sum : ((rs.map (fun r => Complex.exp r)).sum) = (-K : ℂ) := by
    linear_combination hrel
  set ε : ℂ → ℂ := fun r => (ℓ:ℂ)^(p*d) * ((n : ℂ) * Complex.exp r - (p : ℂ) * aeval r gp)
    with hε
  have key : (N : ℂ) = - (rs.map ε).sum := by
    have e2 : (rs.map ε).sum
        = ((ℓ:ℂ)^(p*d)*(n:ℂ)) * (rs.map (fun r => Complex.exp r)).sum
          - (p:ℂ) * ((ℓ:ℂ)^(p*d) * ((rs.map (fun r => aeval r gp)).sum)) := by
      rw [hε, show (fun r => (ℓ:ℂ)^(p*d) * ((n:ℂ)*Complex.exp r - (p:ℂ)*aeval r gp))
            = (fun r => ((ℓ:ℂ)^(p*d)*(n:ℂ))*Complex.exp r - ((ℓ:ℂ)^(p*d)*(p:ℂ))*aeval r gp)
            from by funext r; ring,
          gsub rs (fun r => ((ℓ:ℂ)^(p*d)*(n:ℂ))*Complex.exp r)
            (fun r => ((ℓ:ℂ)^(p*d)*(p:ℂ))*aeval r gp),
          Multiset.sum_map_mul_left, Multiset.sum_map_mul_left]
      ring
    rw [e2, hexp_sum, hS]
    push_cast [hNdef]; ring
  have hεbound : ∀ r ∈ rs, ‖ε r‖ ≤ cc ^ p / (p - 1)! := by
    intro r hr
    have hb := hgp_bound hr
    rw [zsmul_eq_mul, nsmul_eq_mul] at hb
    have hnorm_eq : ‖ε r‖
        = (|ℓ|:ℝ)^(p*d) * ‖(n:ℂ)*Complex.exp r - (p:ℂ)*aeval r gp‖ := by
      rw [hε, norm_mul, norm_pow, Complex.norm_intCast]
    rw [hnorm_eq, show cc ^ p / (p-1)! = (|ℓ|:ℝ)^(p*d) * (c^p/(p-1)!) from by
          rw [hcc]; ring]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hNzero : N = 0 := by
    have hnorm : ‖(N : ℂ)‖ < 1 := by
      rw [key, norm_neg]
      have h1 : ‖(rs.map ε).sum‖ ≤ (rs.map (fun r => ‖ε r‖)).sum := by
        have := norm_multiset_sum_le (rs.map ε); rwa [Multiset.map_map] at this
      have h2 : (rs.map (fun r => ‖ε r‖)).sum ≤ Multiset.card rs • (cc^p/(p-1)!) := by
        have := Multiset.sum_le_card_nsmul (rs.map (fun r => ‖ε r‖)) (cc^p/(p-1)!) (by
          intro x hx; rw [Multiset.mem_map] at hx
          obtain ⟨r, hr, rfl⟩ := hx; exact hεbound r hr)
        rwa [Multiset.card_map] at this
      calc ‖(rs.map ε).sum‖ ≤ (rs.map (fun r => ‖ε r‖)).sum := h1
        _ ≤ Multiset.card rs • (cc^p/(p-1)!) := h2
        _ = B * (cc^p/(p-1)!) := by rw [hB, nsmul_eq_mul]
        _ < 1 := hp_small
    rw [Complex.norm_intCast] at hnorm
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hnorm)
  have hNne : N ≠ 0 := by
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hpdvd : ∀ a : ℤ, a.natAbs < p → 0 < |a| → ¬ (p : ℤ) ∣ a := by
      intro a ha hpos hd
      have hle : (p:ℤ) ≤ |a| := Int.le_of_dvd hpos ((dvd_abs _ _).mpr hd)
      rw [Int.abs_eq_natAbs] at hle
      have : p ≤ a.natAbs := by exact_mod_cast hle
      omega
    have hpK : ¬ (p:ℤ) ∣ K := hpdvd K hp_K (abs_pos.mpr (by positivity))
    have hpℓ : ¬ (p:ℤ) ∣ ℓ := hpdvd ℓ hp_ℓ (abs_pos.mpr hℓne)
    have hpℓpow : ¬ (p:ℤ) ∣ ℓ^(p*d) := fun h => hpℓ (hpi.dvd_of_dvd_pow h)
    intro hN0
    have hdvd : (p:ℤ) ∣ ℓ^(p*d) * K * n := by
      have he : ℓ^(p*d) * K * n = -((p:ℤ) * S) := by rw [hNdef] at hN0; linarith [hN0]
      rw [he]; exact (Dvd.intro _ rfl).neg_right
    rcases hpi.dvd_mul.mp hdvd with h | h
    · rcases hpi.dvd_mul.mp h with h' | h'
      · exact hpℓpow h'
      · exact hpK h'
    · exact hpn h
  exact hNne hNzero

/-- The complex roots of `integralNormalization F` are exactly `ℓ·(roots of F)`,
`ℓ = F.leadingCoeff` (a unit over `ℂ`). The standard "integralize" correspondence:
`integralNormalization F * C ℓ = scaleRoots F ℓ`, mapped to `ℂ`. -/
theorem aroots_integralNormalization (F : ℤ[X]) (hF : F ≠ 0) :
    (integralNormalization F).aroots ℂ
      = (F.aroots ℂ).map (fun r => (F.leadingCoeff : ℂ) * r) := by
  have hℓ : (F.leadingCoeff : ℤ) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  have hℓc : ((F.leadingCoeff : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hℓ
  have hmain := integralNormalization_mul_C_leadingCoeff F
  have h1 : (integralNormalization F * C F.leadingCoeff).aroots ℂ
      = (integralNormalization F).aroots ℂ := by
    rw [mul_comm, aroots_C_mul _ hℓ]
  have h2 : (scaleRoots F F.leadingCoeff).aroots ℂ
      = (F.aroots ℂ).map (fun r => (F.leadingCoeff : ℂ) * r) := by
    rw [aroots_def, map_scaleRoots F F.leadingCoeff (algebraMap ℤ ℂ) (by simpa using hℓc),
        roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (by simpa using hℓc)), ← aroots_def]
    rfl
  rw [← h1, hmain, h2]

/-- **`hsum` for any integer `F`, reduced to the monic case.** If for every monic `G : ℤ[X]`
and every `q : ℤ[X]` the root-sum `∑_{s∈G.aroots} aeval s q` is an integer (`monic_rootsum`
— exactly `sum_aeval_roots_int`, Aristotle job `9a19f72e`), then the `ℓ`-scaled root-sums of
`no_intPoly_exp_relation`'s `hsum` hold for **every** `F : ℤ[X]` with nonzero constant term
(`ℓ = F.leadingCoeff`, `deg gp ≤ m`). Via `integralNormalization F` (monic; roots `= ℓ·F.aroots`)
and `aeval (ℓ·r) (scaleRoots gp ℓ) = ℓ^{deg gp}·aeval r gp`. So once the monic lemma lands,
`hsum` is NOT a π-specific obstruction — the *only* remaining gap is the symmetric-function
construction of the conjugate polynomial. -/
theorem hsum_of_monic_rootsum
    (monic_rootsum : ∀ (G : ℤ[X]), G.Monic → ∀ q : ℤ[X], ∃ T : ℤ,
        ((G.aroots ℂ).map (fun s => aeval s q)).sum = (T : ℂ))
    (F : ℤ[X]) (hF0 : F.eval 0 ≠ 0) :
    ∀ (gp : ℤ[X]) (m : ℕ), gp.natDegree ≤ m → ∃ S : ℤ,
        (F.leadingCoeff : ℂ) ^ m * (((F.aroots ℂ).map (fun r => aeval r gp)).sum)
          = (S : ℂ) := by
  intro gp m hm
  have hF : F ≠ 0 := fun h => hF0 (by rw [h]; simp)
  set ℓ := F.leadingCoeff with hℓ
  have hGmonic : (integralNormalization F).Monic := monic_integralNormalization hF
  have haroots := aroots_integralNormalization F hF
  obtain ⟨T, hT⟩ := monic_rootsum (integralNormalization F) hGmonic (scaleRoots gp ℓ)
  have perroot : ∀ r : ℂ, aeval ((ℓ:ℂ) * r) (scaleRoots gp ℓ)
      = (ℓ:ℂ)^(gp.natDegree) * aeval r gp := by
    intro r
    have h := scaleRoots_eval₂_mul (p := gp) (algebraMap ℤ ℂ) r ℓ
    have hcast : (algebraMap ℤ ℂ) ℓ = (ℓ:ℂ) := by simp
    rw [hcast] at h
    simpa [aeval_def] using h
  have hkey : (ℓ:ℂ)^(gp.natDegree) * (((F.aroots ℂ).map (fun r => aeval r gp)).sum)
      = (T : ℂ) := by
    rw [← hT, haroots, Multiset.map_map]
    rw [show (fun s => aeval s (scaleRoots gp ℓ)) ∘ (fun r => (ℓ:ℂ)*r)
          = (fun r => (ℓ:ℂ)^(gp.natDegree) * aeval r gp) from by funext r; exact perroot r]
    rw [Multiset.sum_map_mul_left]
  refine ⟨ℓ^(m - gp.natDegree) * T, ?_⟩
  have hpow : (ℓ:ℂ)^m = (ℓ:ℂ)^(m - gp.natDegree) * (ℓ:ℂ)^(gp.natDegree) := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hpow, mul_assoc, hkey]; push_cast; ring

/-- **Capstone reduction.** The Lindemann subset-sum relation is impossible, modulo exactly
two named facts. Given a finite family of "conjugates" `θ : ι → ℂ` over `s` with one value
`θ k₀` satisfying `e^{θ k₀} = -1` (Euler, for `θ k₀ = iπ`), it is contradictory to have

* **(monic_rootsum)** the monic root-sum integrality (`sum_aeval_roots_int`, Aristotle
  job `9a19f72e`); and
* **(conjugate polynomial)** an integer polynomial `F` with `F.eval 0 ≠ 0` whose complex
  roots (with multiplicity) are exactly the **nonzero subset-sums** `σ_t = ∑_{k∈t} θ k`.

It assembles `pi_exp_relation` (★), `hsum_of_monic_rootsum`, and `no_intPoly_exp_relation`:
the relation `(K:ℂ) + ∑_{r∈F.aroots} e^r = 0` with `K = #{t : σ_t = 0} > 0` is exactly the
forbidden integer exp-relation. **This is the precise remaining frontier for `π`**: only the
*existence* of the conjugate polynomial `F` (the symmetric-function / Galois construction
over the conjugates of `iπ`) and `monic_rootsum` are still open; everything else is
machine-checked here. Discharging both, with `θ` the conjugate set of `iπ`, kills
`hermite_lindemann` at `π` and makes squaring-the-circle unconditional. -/
theorem subsetSum_relation_impossible
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ)
    (k₀ : ι) (hk₀ : k₀ ∈ s) (hval : Complex.exp (θ k₀) = -1)
    (monic_rootsum : ∀ G : ℤ[X], G.Monic → ∀ q : ℤ[X], ∃ T : ℤ,
        ((G.aroots ℂ).map (fun r => aeval r q)).sum = (T : ℂ))
    (F : ℤ[X]) (hF0 : F.eval 0 ≠ 0)
    (hFroots : F.aroots ℂ
        = (s.powerset.filter (fun t => ∑ k ∈ t, θ k ≠ 0)).val.map
            (fun t => ∑ k ∈ t, θ k)) :
    False := by
  set K : ℤ := ((s.powerset.filter (fun t => ∑ k ∈ t, θ k = 0)).card : ℤ) with hKdef
  have hK : 0 < K := by rw [hKdef]; exact_mod_cast zeroSubsetSum_card_pos s θ
  refine no_intPoly_exp_relation F hF0
    (hsum_of_monic_rootsum monic_rootsum F hF0) K hK ?_
  have hrel := pi_exp_relation s θ k₀ hk₀ hval
  rw [hFroots, Multiset.map_map]
  have hsumeq : ((s.powerset.filter (fun t => ∑ k ∈ t, θ k ≠ 0)).val.map
      ((fun r => Complex.exp r) ∘ (fun t => ∑ k ∈ t, θ k))).sum
      = ∑ t ∈ s.powerset.filter (fun t => ∑ k ∈ t, θ k ≠ 0),
          Complex.exp (∑ k ∈ t, θ k) := by
    rw [Finset.sum]; rfl
  rw [hsumeq, show (K : ℂ)
      = ((s.powerset.filter (fun t => ∑ k ∈ t, θ k = 0)).card : ℂ) from by
        rw [hKdef]; push_cast; ring]
  exact hrel

/-- **Clearing denominators preserving complex roots** (the easy tail of the conjugate
polynomial construction). Any `Q : ℚ[X]` with nonzero constant term has an *integer*
polynomial `F` with the **same complex roots** (with multiplicity) and `F.eval 0 ≠ 0`. Via
`IsLocalization.integerNormalization` (`F.map (ℤ→ℚ) = b·Q`, `b ≠ 0`); a nonzero scalar
leaves the complex roots unchanged, and `0` is a root of neither (since `Q.eval 0 ≠ 0`).
So once the symmetric-function part yields the monic *rational* polynomial with the `σ_t`
as roots, this produces the integer `F` that `subsetSum_relation_impossible` needs. -/
theorem exists_intPoly_aroots_eq (Q : ℚ[X]) (hQ0 : Q.eval 0 ≠ 0) :
    ∃ F : ℤ[X], F.eval 0 ≠ 0 ∧ F.aroots ℂ = Q.aroots ℂ := by
  have hQne : Q ≠ 0 := fun h => hQ0 (by rw [h]; simp)
  obtain ⟨b, hb, hbeq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) Q
  set F : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) Q with hF
  have hbne : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb
  have hinjℚℂ : Function.Injective (algebraMap ℚ ℂ) := FaithfulSMul.algebraMap_injective ℚ ℂ
  have hFne : F ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at hbeq
    exact (smul_ne_zero hbne hQne) hbeq.symm
  have hmapℂ : F.map (algebraMap ℤ ℂ) = (b : ℤ) • Q.map (algebraMap ℚ ℂ) := by
    have htower : (algebraMap ℤ ℂ) = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) := by
      rw [IsScalarTower.algebraMap_eq ℤ ℚ ℂ]
    rw [htower, ← Polynomial.map_map, hbeq]
    simp only [← Polynomial.coe_mapRingHom]
    exact map_zsmul (Polynomial.mapRingHom (algebraMap ℚ ℂ)) b Q
  have haroots : F.aroots ℂ = Q.aroots ℂ := by
    rw [aroots_def, aroots_def, hmapℂ, zsmul_eq_mul, ← Polynomial.C_eq_intCast, roots_C_mul]
    exact_mod_cast hbne
  have hQroot : (0 : ℂ) ∉ Q.aroots ℂ := by
    rw [mem_aroots]
    rintro ⟨-, h⟩
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero] at h
    exact hQ0 (hinjℚℂ (by simpa using h))
  refine ⟨F, ?_, haroots⟩
  intro hFeval
  apply hQroot
  rw [← haroots, mem_aroots]
  exact ⟨hFne, by rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, hFeval]; simp⟩

/-- **Elementary symmetric functions of the conjugates are rational** (the arithmetic core
of the symmetric-function descent). For a monic `G : ℚ[X]`, every `esymm j` of its complex
roots `G.aroots ℂ` lies in the range of `algebraMap ℚ ℂ`. Vieta (`coeff_eq_esymm_roots_of_card`):
`esymm j = ±G.coeff (deg − j)`, which is rational. Building block toward the conjugate
polynomial's coefficients (which are `ℤ`-polynomials in these `esymm` values, hence rational
by the fundamental theorem of symmetric polynomials — the remaining `subsetSum_poly_descends`
step, Aristotle leaf `tools/aristotle/pi-conjugate-poly-symmetric-prompt.txt`). -/
theorem esymm_aroots_mem_range (G : ℚ[X]) (hG : G.Monic) (j : ℕ) :
    (G.aroots ℂ).esymm j ∈ Set.range (algebraMap ℚ ℂ) := by
  set p : ℂ[X] := G.map (algebraMap ℚ ℂ) with hp
  have hpmonic : p.Monic := hG.map _
  have hcard : Multiset.card p.roots = p.natDegree :=
    (splits_iff_card_roots.1 (IsAlgClosed.splits p))
  have hroots_eq : G.aroots ℂ = p.roots := by rw [aroots_def]
  rw [hroots_eq]
  rcases Nat.lt_or_ge p.natDegree j with hj | hj
  · have hz : p.roots.esymm j = 0 := by
      rw [Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega),
          Multiset.map_zero, Multiset.sum_zero]
    rw [hz]; exact ⟨0, by simp⟩
  · set k : ℕ := p.natDegree - j with hk
    have hkle : k ≤ p.natDegree := Nat.sub_le _ _
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_card hcard hkle
    rw [hpmonic.leadingCoeff, one_mul] at hvieta
    have hjk : p.natDegree - k = j := by omega
    rw [hjk] at hvieta
    have hcoeff : p.coeff k = algebraMap ℚ ℂ (G.coeff k) := by rw [hp, coeff_map]
    refine ⟨(-1)^j * G.coeff k, ?_⟩
    rw [map_mul, map_pow, map_neg, map_one]
    have hsq : ((-1:ℂ))^j * ((-1:ℂ))^j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hesymm : p.roots.esymm j = (-1)^j * p.coeff k := by
      rw [hvieta, ← mul_assoc, hsq, one_mul]
    rw [hesymm, hcoeff]

/-- **The conjugate polynomial descends to `ℚ[X]` — modulo the single fact that the
subset-sum `esymm` is rational.** If every elementary symmetric function `esymm j` of a
multiset `σs : Multiset ℂ` is rational, then `∏_{a ∈ σs} (X − a)` lies in `lifts (ℚ → ℂ)`,
i.e. it is the image of a polynomial in `ℚ[X]`. Via Vieta (`Multiset.prod_X_sub_C_coeff`:
each coefficient is `±esymm`) + `Polynomial.lifts_iff_coeff_lifts`.

For the `π` conjugate polynomial, `σs` is the multiset of subset-sums `{σ_t}`; combined with
the FUNDAMENTAL remaining fact `subsetSum_esymm_rational` (`esymm` of the subset-sums is
rational — symmetric in the conjugates; see
`tools/aristotle/pi-conjugate-poly-symmetric-prompt.txt`) this descends the conjugate
polynomial to `ℚ[X]`, after which `exists_intPoly_aroots_eq` produces the integer `F` and
`subsetSum_relation_impossible` finishes. So the ENTIRE remaining gap is
`subsetSum_esymm_rational`. -/
theorem subsetSum_poly_lifts (σs : Multiset ℂ)
    (hesymm : ∀ j, σs.esymm j ∈ Set.range (algebraMap ℚ ℂ)) :
    (σs.map (fun a => X - C a)).prod ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro k
  rcases le_or_gt k (Multiset.card σs) with hk | hk
  · rw [Multiset.prod_X_sub_C_coeff σs hk]
    obtain ⟨q, hq⟩ := hesymm (Multiset.card σs - k)
    exact ⟨(-1)^(Multiset.card σs - k) * q, by rw [map_mul, map_pow, map_neg, map_one, hq]⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; exact hk)]
    exact ⟨0, by simp⟩

/-- **Removing the zero roots** (the `X^K`-factoring glue). Any `Q : ℚ[X]` (`Q ≠ 0`) has a
factor `Q' : ℚ[X]` with `Q'.eval 0 ≠ 0` whose complex roots are exactly the **nonzero** roots
of `Q`. Via `Q = X^{mult} · Q'` (`exists_eq_pow_rootMultiplicity_mul_and_not_dvd`): the
`X^{mult}` contributes only zero roots, `Q'` contributes the rest (none zero). Lets the
descended conjugate polynomial (whose roots are ALL subset-sums `σ_t`, including `K` zeros)
be replaced by one whose roots are just the nonzero `σ_t`, as `subsetSum_relation_impossible`
requires. -/
theorem exists_ratPoly_removeZeroRoots (Q : ℚ[X]) (hQ : Q ≠ 0) :
    ∃ Q' : ℚ[X], Q'.eval 0 ≠ 0 ∧ (Q.aroots ℂ).filter (fun r => r ≠ 0) = Q'.aroots ℂ := by
  classical
  obtain ⟨Q', hQeq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ (0 : ℚ)
  rw [map_zero, sub_zero] at hQeq hndvd
  have hcoeff : Q'.coeff 0 ≠ 0 := fun hc => hndvd (X_dvd_iff.mpr hc)
  have hQ'eval : Q'.eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero]; exact hcoeff
  have hQ'ne : Q' ≠ 0 := fun h => hcoeff (by rw [h]; simp)
  refine ⟨Q', hQ'eval, ?_⟩
  set m := Q.rootMultiplicity 0 with hm
  have hXmne : (X ^ m : ℚ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  have haroots : Q.aroots ℂ = (X ^ m : ℚ[X]).aroots ℂ + Q'.aroots ℂ := by
    conv_lhs => rw [hQeq]
    rw [aroots_mul (mul_ne_zero hXmne hQ'ne)]
  have hXm : (X ^ m : ℚ[X]).aroots ℂ = Multiset.replicate m 0 := by
    rw [aroots_def, Polynomial.map_pow, map_X, roots_pow, roots_X, Multiset.nsmul_singleton]
  have hzero_notmem : (0 : ℂ) ∉ Q'.aroots ℂ := by
    rw [mem_aroots]
    rintro ⟨-, h⟩
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero] at h
    exact hQ'eval (by exact_mod_cast (FaithfulSMul.algebraMap_injective ℚ ℂ) (by simpa using h))
  rw [haroots, hXm, Multiset.filter_add]
  rw [Multiset.filter_eq_nil.mpr (fun x hx => by
        rw [Multiset.eq_of_mem_replicate hx]; simp)]
  rw [zero_add,
    Multiset.filter_eq_self.mpr (by intro x hx hx0; subst hx0; exact hzero_notmem hx)]

end LeanFormalizations.Transcendence

end
-- END SOURCE LeanPaper/ExternalPi/PiLindemann.lean

-- BEGIN SOURCE LeanPaper/ExternalPi/HermiteLindemann.lean
section
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# `(π : ℂ)` is algebraic over `ℚ` whenever real `π` is (the iπ-conjugate input)

A small transport helper used by the π-Lindemann assembly (`MonicRootSums.lean`,
`transcendental_pi_of_subsetSumEsymm`). It lifts algebraicity of `π` along the tower
`ℚ → ℝ → ℂ`, the first step in showing `iπ` is algebraic.

**History.** This file formerly cited Hermite–Lindemann (`axiom hermite_lindemann`) and
derived a conditional `transcendental_pi` from it. That axiom is now **fully discharged**:
`Transcendence.transcendental_pi_axiomClean` (in `PiTranscendental.lean`) proves
`Transcendental ℚ Real.pi` from first principles — analytic part (`exp_polynomial_approx`
assembly) + the algebraic part (symmetric functions over the Galois conjugates of `iπ`,
`SubsetSumEsymm.subsetSum_esymm_rational`). The axiom and its dependent theorem have been
deleted; the repo carries **no math axiom**.
-/

open Complex

namespace LeanFormalizations.Transcendence

/-- `(π : ℂ)` is algebraic over `ℚ` whenever the real `π` is — transport along the
tower `ℚ → ℝ → ℂ`. -/
theorem isAlgebraic_pi_complex_of_real (hpi : IsAlgebraic ℚ Real.pi) :
    IsAlgebraic ℚ (Real.pi : ℂ) := by
  have h := hpi.algebraMap (A := ℂ)
  simpa using h

end LeanFormalizations.Transcendence

end
-- END SOURCE LeanPaper/ExternalPi/HermiteLindemann.lean

-- BEGIN SOURCE LeanPaper/ExternalPi/MonicRootSums.lean
section
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# Power sums / symmetric functions of the roots of a monic integer polynomial are integers

This file discharges **fact (a)** of the π-Lindemann reduction (`PiLindemann.lean`): the
sum `∑_{r ∈ f.aroots ℂ} aeval r g` of any integer polynomial `g` over the complex roots of
a **monic** integer polynomial `f` is an integer (`sum_aeval_roots_int`). This is exactly the
`monic_rootsum` hypothesis of `hsum_of_monic_rootsum` (and hence of
`subsetSum_relation_impossible`).

The chain is Vieta + Newton's identities:
* `roots_esymm_int` — the elementary symmetric functions `esymm j` of `f.aroots ℂ` are
  integers (Vieta, `coeff_eq_esymm_roots_of_card`);
* `power_sum_int` — the power sums `∑ rᵏ` are integers (Newton's identities,
  `MvPolynomial.psum_eq_mul_esymm_sub_sum`, strong induction);
* `sum_aeval_roots_int` — hence `∑ g(r)` is an integer for any `g ∈ ℤ[X]`.

**Provenance.** This proof was produced by Harmonic's Aristotle auto-formalizer (job
`9a19f72e`, prompt archived at `tools/aristotle/pi-sum-aeval-roots-int-prompt.txt`) and then
**independently verified in this repository's kernel** (at this repo's mathlib pin):
`#print axioms sum_aeval_roots_int = [propext, Classical.choice, Quot.sound]` (no `sorry`, no
added axiom). Ported verbatim into the project namespace.
-/
-- This file is an Aristotle-ported proof verified under `import Mathlib`; we keep that
-- broad import (rather than the project's usual targeted imports) to match the exact
-- environment in which it was kernel-verified axiom-clean.

open Polynomial Finset

namespace LeanFormalizations.Transcendence

/-- The elementary symmetric functions of the complex roots (with multiplicity) of a
monic integer polynomial are integers (Vieta's formulas). -/
theorem roots_esymm_int (f : Polynomial Int) (hf : f.Monic) (j : ℕ) :
    ∃ m : ℤ, (f.aroots Complex).esymm j = (m : Complex) := by
  set fC : Polynomial ℂ := f.map (algebraMap ℤ ℂ) with hfC_eq
  by_cases hj : j > f.natDegree
  · use 0; simp [Multiset.esymm]
    rw [Multiset.map_eq_zero.mpr] <;> norm_num
    exact Multiset.eq_zero_of_forall_notMem fun x hx => by
      have := Multiset.mem_powersetCard.mp hx
      linarith [Multiset.card_le_card this.1,
        show Multiset.card (f.aroots ℂ) ≤ f.natDegree from by
          erw [Polynomial.aroots]
          exact le_trans (Polynomial.card_roots' _)
            (by erw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero] ; aesop)]
  · have h_coeff : fC.coeff (f.natDegree - j) = fC.leadingCoeff *
        (-1) ^ (f.natDegree - (f.natDegree - j)) *
          fC.roots.esymm (f.natDegree - (f.natDegree - j)) := by
      have hdeg : fC.natDegree = f.natDegree := hf.natDegree_map (algebraMap ℤ ℂ)
      convert Polynomial.coeff_eq_esymm_roots_of_card _ _ <;>
        first
          | rfl
          | exact hdeg.symm
          | exact IsAlgClosed.card_roots_eq_natDegree
          | (rw [hdeg]; exact Nat.sub_le _ _)
    simp_all +decide [Polynomial.coeff_map, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
    simp_all +decide [Nat.sub_sub_self hj, Polynomial.aroots_def]
    exact ⟨f.coeff (f.natDegree - j) * (-1) ^ j, by push_cast [h_coeff] ; ring_nf; aesop⟩

/-- The `k`-th power sum of the complex roots (with multiplicity) of a monic integer
polynomial is an integer. -/
theorem power_sum_int (f : Polynomial Int) (hf : f.Monic) (k : ℕ) :
    ∃ m : ℤ, ((f.aroots Complex).map (fun r => r ^ k)).sum = (m : Complex) := by
  set S := (f.aroots (Complex))
  set d := S.card with hd
  obtain ⟨v, hv⟩ : ∃ v : Fin d → ℂ, Multiset.ofList (List.ofFn v) = S := by
    obtain ⟨l, hl⟩ : ∃ l : List ℂ, l.length = d ∧ Multiset.ofList l = S := by
      exact ⟨S.toList, by simpa, by simp⟩
    use fun i => l[i]!
    convert hl.2
    refine' List.ext_get _ _ <;> aesop
  have h_ind : ∀ k, ∃ m : ℤ, (MvPolynomial.aeval v (MvPolynomial.psum (Fin d) ℤ k)) = m := by
    intro k
    induction' k using Nat.strong_induction_on with k ih
    by_cases hk : 0 < k <;> simp_all +decide [MvPolynomial.psum_eq_mul_esymm_sub_sum]
    · have h_esymm_int :
          ∀ n, ∃ m : ℤ, (MvPolynomial.aeval v (MvPolynomial.esymm (Fin d) ℤ n)) = m := by
        intro n
        have := roots_esymm_int f hf n
        simp_all +decide [MvPolynomial.aeval_esymm_eq_multiset_esymm]
        exact this
      choose! m hm using h_esymm_int; choose! n hn using ih; simp_all +decide
      rw [Finset.sum_congr rfl fun x hx => by rw [hn _ <| by aesop]] ; norm_cast ; aesop
    · exact ⟨_, rfl⟩
  convert h_ind k
  simp +decide [← hv, MvPolynomial.psum]
  rw [List.sum_ofFn] ; rfl

/-- **The sum of an integer polynomial `g` evaluated over the complex roots (with
multiplicity) of a MONIC integer polynomial `f` is an integer.** Discharges the
`monic_rootsum` hypothesis of `PiLindemann.hsum_of_monic_rootsum` /
`subsetSum_relation_impossible`. -/
theorem sum_aeval_roots_int (f : Polynomial Int) (hf : f.Monic) (g : Polynomial Int) :
    ∃ N : Int,
      ((f.aroots Complex).map (fun r => Polynomial.aeval r g)).sum = (N : Complex) := by
  have h_eval : ∀ r : ℂ, (aeval r) g
      = ∑ i ∈ Finset.range (g.natDegree + 1), (g.coeff i : ℂ) * r ^ i := by
    simp +decide [Polynomial.aeval_eq_sum_range]
  have h_sum : ((f.aroots ℂ).map (fun r => (aeval r) g)).sum
      = ∑ i ∈ Finset.range (g.natDegree + 1),
          ((f.aroots ℂ).map (fun r => (g.coeff i : ℂ) * r ^ i)).sum := by
    induction' (f.aroots ℂ) using Multiset.induction_on with x s ih <;>
      simp_all +decide [Finset.sum_add_distrib]
  have h_power_sum : ∀ i : ℕ, ∃ m : ℤ, ((f.aroots ℂ).map (fun r => r ^ i)).sum = (m : ℂ) :=
    fun i => power_sum_int f hf i
  choose m hm using h_power_sum; simp_all +decide [Multiset.sum_map_mul_left]
  exact ⟨∑ x ∈ Finset.range (g.natDegree + 1), g.coeff x * m x, by push_cast; rfl⟩

/-! ### Fact (a) discharged: the conjugate-relation impossibility, no longer hypothetical

With `sum_aeval_roots_int` proven, the `monic_rootsum` hypothesis of
`subsetSum_relation_impossible` is satisfied unconditionally. Only the conjugate-polynomial
existence `hFroots` (the symmetric-function construction, fact (b)) remains. -/

/-- **`subsetSum_relation_impossible`, with fact (a) discharged.** Given a "conjugate"
family `θ` over `s` with `e^{θ k₀} = -1`, it is contradictory for an *integer* polynomial
`F` (with `F.eval 0 ≠ 0`) to have complex roots exactly the nonzero subset-sums `σ_t`. The
monic root-sum integrality is now supplied by `sum_aeval_roots_int`; the **sole** remaining
hypothesis is the conjugate-polynomial existence `hFroots` (fact (b), the symmetric-function
construction over the conjugates of `iπ`). -/
theorem subsetSum_relation_impossible_of_conjugatePoly
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ)
    (k₀ : ι) (hk₀ : k₀ ∈ s) (hval : Complex.exp (θ k₀) = -1)
    (F : Polynomial ℤ) (hF0 : F.eval 0 ≠ 0)
    (hFroots : F.aroots ℂ
        = (s.powerset.filter (fun t => ∑ k ∈ t, θ k ≠ 0)).val.map
            (fun t => ∑ k ∈ t, θ k)) :
    False :=
  subsetSum_relation_impossible s θ k₀ hk₀ hval
    (fun G hG q => sum_aeval_roots_int G hG q) F hF0 hFroots

/-- **The π-Lindemann reduction, complete modulo ONE fact.** Given a "conjugate" family `θ`
over `s` with `e^{θ k₀} = -1` (Euler, for `θ k₀ = iπ`), it is contradictory for the
elementary symmetric functions of the multiset of subset-sums `{∑_{k∈t} θ k}` to all be
rational (`hesymm`).

This assembles the *entire* algebraic part of Hermite–Lindemann at `π`, every step
machine-checked and axiom-clean:
`subsetSum_poly_lifts` (the conjugate polynomial `∏(X − σ_t)` descends to `ℚ[X]` from
`hesymm`) → `exists_ratPoly_removeZeroRoots` (drop the `K` zero roots) →
`exists_intPoly_aroots_eq` (clear denominators to an integer `F`, `F.eval 0 ≠ 0`, roots = the
nonzero `σ_t`) → `subsetSum_relation_impossible_of_conjugatePoly` (fact (a),
`sum_aeval_roots_int`, + the analytic engine `no_intPoly_exp_relation`).

**The SOLE remaining open input is `hesymm`** — that the subset-sum `esymm` is rational
(`subsetSum_esymm_rational`, the fundamental theorem of symmetric polynomials applied to the
subset-sums; Aristotle job `b7252abe`). Instantiating `θ` at the Galois conjugates of `iπ`
and supplying `hesymm` discharges `hermite_lindemann` at `π` and makes squaring-the-circle
unconditional. -/
theorem subsetSum_relation_impossible_of_esymm
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (θ : ι → ℂ)
    (k₀ : ι) (hk₀ : k₀ ∈ s) (hval : Complex.exp (θ k₀) = -1)
    (hesymm : ∀ j, ((s.powerset).val.map (fun t => ∑ k ∈ t, θ k)).esymm j
                ∈ Set.range (algebraMap ℚ ℂ)) :
    False := by
  classical
  set σs : Multiset ℂ := (s.powerset).val.map (fun t => ∑ k ∈ t, θ k) with hσs
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).mp (subsetSum_poly_lifts σs hesymm)
  have hPmonic : (σs.map (fun a => X - C a)).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)
  have hQne : Q ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at hQ
    exact hPmonic.ne_zero hQ.symm
  have hQaroots : Q.aroots ℂ = σs := by
    rw [aroots_def, hQ, roots_multiset_prod_X_sub_C]
  obtain ⟨Q', hQ'0, hQ'roots⟩ := exists_ratPoly_removeZeroRoots Q hQne
  obtain ⟨F, hF0, hFaroots⟩ := exists_intPoly_aroots_eq Q' hQ'0
  apply subsetSum_relation_impossible_of_conjugatePoly s θ k₀ hk₀ hval F hF0
  rw [hFaroots, ← hQ'roots, hQaroots, hσs, Multiset.filter_map]
  congr 1

/-- **`Transcendental ℚ π`, modulo the single fact `hsse`** (= `subsetSum_esymm_rational`,
Aristotle job `b7252abe`). This is the complete machine-checked assembly of Lindemann's
π-transcendence: instantiate the conjugate machinery at `α = iπ`. If `π` were algebraic then
so is `α = iπ` (≠ 0); index the complex roots of `M = minpoly ℚ (iπ)` by `Fin d`, with `iπ`
among them and `e^{iπ} = -1` (Euler); `hsse` supplies that the subset-sum `esymm` is rational,
so `subsetSum_relation_impossible_of_esymm` derives a contradiction.

Once `hsse` is discharged (Aristotle `b7252abe`, kernel-verified), this becomes an
unconditional `Transcendental ℚ Real.pi`, killing `HermiteLindemann.hermite_lindemann` at `π`
and making `squaring_the_circle_impossible_uncond` fully axiom-clean. -/
theorem transcendental_pi_of_subsetSumEsymm
    (hsse : ∀ (n : ℕ) (θ : Fin n → ℂ) (G : ℚ[X]), G.Monic →
        (G.map (algebraMap ℚ ℂ)).roots = (Finset.univ : Finset (Fin n)).val.map θ →
        ∀ j, ((Finset.univ.powerset.val.map (fun t => ∑ k ∈ t, θ k)).esymm j)
          ∈ Set.range (algebraMap ℚ ℂ)) :
    Transcendental ℚ Real.pi := by
  intro hpi
  have hpiC : IsAlgebraic ℚ (Real.pi : ℂ) := isAlgebraic_pi_complex_of_real hpi
  have hI : IsAlgebraic ℚ Complex.I := isAlgebraic_iff_isIntegral.mpr Complex.isIntegral_rat_I
  have hIpi : IsAlgebraic ℚ (Complex.I * (Real.pi : ℂ)) := by
    rw [isAlgebraic_iff_isIntegral] at hI hpiC ⊢; exact hI.mul hpiC
  set α : ℂ := Complex.I * (Real.pi : ℂ) with hα
  have hint : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp hIpi
  set M : ℚ[X] := minpoly ℚ α with hM
  have hMmonic : M.Monic := minpoly.monic hint
  have hMroot : aeval α M = 0 := minpoly.aeval ℚ α
  set S : Multiset ℂ := M.aroots ℂ with hS
  set d : ℕ := Multiset.card S with hd
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin d → ℂ, (↑(List.ofFn θ) : Multiset ℂ) = S := by
    obtain ⟨l, hl_len, hl⟩ : ∃ l : List ℂ, l.length = d ∧ (↑l : Multiset ℂ) = S :=
      ⟨S.toList, by simp [hd], by simp⟩
    refine ⟨fun i => l[(i.cast hl_len.symm)], ?_⟩
    rw [← hl]; congr 1
    apply List.ext_getElem (by simp [hl_len]) (fun n h1 h2 => by simp)
  have hθuniv : (Finset.univ : Finset (Fin d)).val.map θ = S := by
    rw [Fin.univ_val_map]; exact hθ
  have hαmem : α ∈ S := by
    rw [hS, mem_aroots]; exact ⟨minpoly.ne_zero hint, hMroot⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, θ k₀ = α := by
    rw [← hθuniv, Multiset.mem_map] at hαmem
    obtain ⟨k₀, _, hk₀⟩ := hαmem; exact ⟨k₀, hk₀⟩
  have hval : Complex.exp (θ k₀) = -1 := by
    rw [hk₀, hα, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I]
  have hroots : (M.map (algebraMap ℚ ℂ)).roots = (Finset.univ : Finset (Fin d)).val.map θ := by
    rw [← aroots_def, ← hS, hθuniv]
  exact subsetSum_relation_impossible_of_esymm Finset.univ θ k₀ (Finset.mem_univ k₀) hval
    (fun j => hsse d θ M hMmonic hroots j)

end LeanFormalizations.Transcendence

end
-- END SOURCE LeanPaper/ExternalPi/MonicRootSums.lean

-- BEGIN SOURCE LeanPaper/ExternalPi/SubsetSumEsymm.lean
section
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# The subset-sum `esymm` is rational — the last open fact of π-Lindemann

This file supplies the single remaining input of `MonicRootSums.transcendental_pi_of_subsetSumEsymm`:
for `θ : Fin n → ℂ` the complex roots of a monic `G : ℚ[X]`, the elementary symmetric
functions of the multiset of all subset-sums `{∑_{k∈t} θ k}` are rational
(`subsetSum_esymm_rational`). This is the **fundamental theorem of symmetric polynomials**
applied to the subset-sums: the family is symmetric in `θ`, so its `esymm` is a polynomial in
the elementary symmetric functions of `θ` (= ± coefficients of `G`, Vieta), hence rational.

**Provenance.** Produced by Harmonic's Aristotle auto-formalizer (job `b7252abe`, prompt
`tools/aristotle/pi-subsetsum-esymm-submitted.txt`) and **independently kernel-verified** in
this repo: `#print axioms subsetSum_esymm_rational = [propext,
Classical.choice, Quot.sound]` (no `sorry`, no added axiom). Ported verbatim. The four helper
lemmas (`ringHom_map_multiset_esymm`, `subsetSum_esymm_isSymmetric`, `esymm_theta_mem_range`,
`aeval_mem_range`) coincide with the local roadmap independently developed this lap.
-/

open scoped BigOperators Nat Classical
open Polynomial

namespace LeanFormalizations.Transcendence.SubsetSumEsymm

open MvPolynomial Multiset Finset

/-- A ring homomorphism commutes with `Multiset.esymm`. -/
lemma ringHom_map_multiset_esymm {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (s : Multiset R) (m : ℕ) :
    f (s.esymm m) = (s.map f).esymm m := by
  unfold Multiset.esymm
  induction' s using Multiset.induction_on with a s ih generalizing m
  · cases m <;> simp +decide [Multiset.powersetCard_zero_left, Multiset.powersetCard_zero_right]
  · rcases m with ( _ | m ) <;> simp_all +decide [ Multiset.powersetCard_cons ]
    simp +decide [ ← ih, Multiset.sum_map_mul_left ]

/-- The `m`-th elementary symmetric function of the subset-sums of the variables `X k`
(`k : Fin n`) is a symmetric polynomial. -/
lemma subsetSum_esymm_isSymmetric (n m : ℕ) :
    (((Finset.univ.powerset : Finset (Finset (Fin n))).val.map
        (fun t => Finset.sum t (fun k => MvPolynomial.X k))
        : Multiset (MvPolynomial (Fin n) ℚ)).esymm m).IsSymmetric := by
  intro e
  set M : Multiset (MvPolynomial (Fin n) ℚ) :=
    (Finset.univ.powerset : Finset (Finset (Fin n))).val.map
      (fun t => Finset.sum t (fun k => MvPolynomial.X k)) with hM
  -- `rename e` is a ring hom, so it commutes with `Multiset.esymm`.
  have h1 : (MvPolynomial.rename e) (M.esymm m)
      = (M.map (MvPolynomial.rename e).toRingHom).esymm m :=
    ringHom_map_multiset_esymm (MvPolynomial.rename e).toRingHom M m
  rw [h1]
  -- The renamed family of subset-sums is just a permutation of the original family,
  -- so the multiset `M` is invariant under `rename e`.
  have hMmap : M.map (MvPolynomial.rename e).toRingHom = M := by
    rw [hM, Multiset.map_map]
    have hfun : (⇑(MvPolynomial.rename e).toRingHom ∘ fun t => Finset.sum t (fun k => MvPolynomial.X k))
        = (fun t : Finset (Fin n) => Finset.sum t (fun k => (MvPolynomial.X k : MvPolynomial (Fin n) ℚ)))
          ∘ (Equiv.finsetCongr e) := by
      funext t
      simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum,
        MvPolynomial.rename_X, Equiv.finsetCongr_apply, Finset.sum_map,
        Function.Embedding.coeFn_mk]
    rw [hfun, ← Multiset.map_map]
    congr 1
    rw [Finset.powerset_univ]
    exact Multiset.map_univ_val_equiv (Equiv.finsetCongr e)
  rw [hMmap]

/-- Vieta: the elementary symmetric functions of the complex roots `theta` of a monic
rational polynomial `G` are rational. -/
lemma esymm_theta_mem_range (n : ℕ) (theta : Fin n → ℂ) (G : Polynomial ℚ)
    (hGmonic : G.Monic)
    (hroots : (G.map (algebraMap ℚ ℂ)).roots
      = (Finset.univ : Finset (Fin n)).val.map theta)
    (i : ℕ) :
    ((Finset.univ : Finset (Fin n)).val.map theta).esymm i ∈ Set.range (algebraMap ℚ ℂ) := by
  by_cases hi_le_d : i ≤ G.natDegree
  · have h_vieta : Multiset.esymm (Multiset.map theta (Finset.univ.val)) i = (-1 : ℂ) ^ i * Polynomial.coeff (G.map (algebraMap ℚ ℂ)) (G.natDegree - i) := by
      have h_coeff_eq_esymm_roots : Polynomial.coeff (G.map (algebraMap ℚ ℂ)) (G.natDegree - i) = Polynomial.leadingCoeff (G.map (algebraMap ℚ ℂ)) * (-1)^(G.natDegree - (G.natDegree - i)) * Multiset.esymm (G.map (algebraMap ℚ ℂ)).roots (G.natDegree - (G.natDegree - i)) := by
        convert Polynomial.coeff_eq_esymm_roots_of_card _ _ using 1
        all_goals try infer_instance
        · rw [ Polynomial.natDegree_map_of_leadingCoeff_ne_zero ] ; aesop
        · exact IsAlgClosed.card_roots_eq_natDegree
        · rw [ Polynomial.natDegree_map ] ; omega
      simp_all +decide [ Nat.sub_sub_self hi_le_d ]
      by_cases hi : Even i <;> simp_all +decide
    exact ⟨ ( -1 ) ^ i * G.coeff ( G.natDegree - i ), by aesop ⟩
  · rw [ ← hroots, Multiset.esymm ]
    rw [ Multiset.sum_eq_zero ] <;> norm_num
    intro x y hy hy' hx; have := Polynomial.card_roots' ( Polynomial.map ( algebraMap ℚ ℂ ) G ) ; simp_all +decide
    exact absurd ( Multiset.card_le_card hy ) ( by simpa [ hy', List.length_ofFn ] using by linarith )

/-- Evaluating a rational multivariate polynomial at all-rational points yields a rational
number. -/
lemma aeval_mem_range {n : ℕ} (g : Fin n → ℂ) (q : MvPolynomial (Fin n) ℚ)
    (hg : ∀ i, g i ∈ Set.range (algebraMap ℚ ℂ)) :
    (aeval g q : ℂ) ∈ Set.range (algebraMap ℚ ℂ) := by
  choose f hf using hg
  use MvPolynomial.eval f q; induction q using MvPolynomial.induction_on <;> aesop

end LeanFormalizations.Transcendence.SubsetSumEsymm

namespace LeanFormalizations.Transcendence

open SubsetSumEsymm MvPolynomial in
/-- **The subset-sum `esymm` is rational** (fundamental theorem of symmetric polynomials).
The single remaining input to `transcendental_pi_of_subsetSumEsymm`. Verified axiom-clean. -/
theorem subsetSum_esymm_rational (n : ℕ) (theta : Fin n → ℂ) (G : Polynomial ℚ)
    (hGmonic : G.Monic)
    (hroots : (G.map (algebraMap ℚ ℂ)).roots
      = (Finset.univ : Finset (Fin n)).val.map theta)
    (j : ℕ) :
    (((Finset.univ.powerset : Finset (Finset (Fin n))).val.map
        (fun t => Finset.sum t (fun k => theta k))).esymm j)
      ∈ Set.range (algebraMap ℚ ℂ) := by
  set M : Multiset (MvPolynomial (Fin n) ℚ) := ((Finset.univ.powerset : Finset (Finset (Fin n))).val.map (fun t => Finset.sum t (fun k => MvPolynomial.X k)))
  set p : MvPolynomial (Fin n) ℚ := M.esymm j
  have h_eval : MvPolynomial.aeval theta p = (Multiset.map (fun t => ∑ k ∈ t, theta k) (Finset.univ.powerset : Finset (Finset (Fin n))).val).esymm j := by
    have h1 : MvPolynomial.aeval theta p
        = (M.map (MvPolynomial.aeval theta).toRingHom).esymm j := by
      rw [show MvPolynomial.aeval theta p = (MvPolynomial.aeval theta).toRingHom p from rfl]
      exact ringHom_map_multiset_esymm (MvPolynomial.aeval theta).toRingHom M j
    rw [h1]
    congr 1
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro t _
    simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum,
      MvPolynomial.aeval_X]
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (Fin n) ℚ, MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℚ (i + 1)) q = p := by
    have h_surjective : Function.Surjective (MvPolynomial.esymmAlgHom (Fin n) ℚ n) := by
      apply MvPolynomial.esymmAlgHom_surjective; norm_num
    obtain ⟨ q, hq ⟩ := h_surjective ⟨ p, by
      rw [MvPolynomial.mem_symmetricSubalgebra]
      convert SubsetSumEsymm.subsetSum_esymm_isSymmetric n j using 1 ⟩
    generalize_proofs at *
    exact ⟨ q, by simpa [ MvPolynomial.esymmAlgHom_apply ] using congr_arg Subtype.val hq ⟩
  have h_comp : MvPolynomial.aeval theta p = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.aeval theta (MvPolynomial.esymm (Fin n) ℚ (i + 1))) q := by
    rw [ ← hq, MvPolynomial.comp_aeval_apply ]
  have h_aeval_esymm : ∀ i : Fin n, MvPolynomial.aeval theta (MvPolynomial.esymm (Fin n) ℚ (i + 1)) = (Finset.univ.val.map theta).esymm (i + 1) := by
    intro i; exact (by
    convert MvPolynomial.aeval_esymm_eq_multiset_esymm ( Fin n ) ℚ ( i + 1 ) theta using 1)
  have h_aeval_mem_range : MvPolynomial.aeval (fun i : Fin n => (Finset.univ.val.map theta).esymm (i + 1)) q ∈ Set.range (algebraMap ℚ ℂ) := by
    apply SubsetSumEsymm.aeval_mem_range
    exact fun i => SubsetSumEsymm.esymm_theta_mem_range n theta G hGmonic hroots _
  aesop

end LeanFormalizations.Transcendence

end
-- END SOURCE LeanPaper/ExternalPi/SubsetSumEsymm.lean

-- BEGIN SOURCE LeanPaper/ExternalPi/PiTranscendental.lean
section
/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-
# Transcendence of `π` — unconditional, fully machine-checked

The capstone: `Transcendental ℚ Real.pi`, axiom-clean. Combines
`MonicRootSums.transcendental_pi_of_subsetSumEsymm` (the full Lindemann conjugate-machinery
assembly at `α = iπ`) with `SubsetSumEsymm.subsetSum_esymm_rational` (the fundamental
theorem of symmetric polynomials applied to the subset-sums) — its sole remaining input.

Every step from "`π` algebraic ⟹ `False`" is machine-checked here; `#print axioms` is the
bare trust base `[propext, Classical.choice, Quot.sound]` — **no math axiom**. This discharges
the `α = iπ` instance of `HermiteLindemann.hermite_lindemann`, so squaring-the-circle is now
provably impossible with no transcendence hypothesis and no cited axiom (see
`transcendental_pi` here vs. the conditional `Constructible.squaring_the_circle_impossible`).
-/

namespace LeanFormalizations.Transcendence

/-- **Transcendence of `π`** over `ℚ` (Lindemann, 1882) — fully machine-checked, axiom-clean.
Assembled from the conjugate machinery (`transcendental_pi_of_subsetSumEsymm`) and the
fundamental theorem of symmetric polynomials (`subsetSum_esymm_rational`). `#print axioms` =
`[propext, Classical.choice, Quot.sound]`. -/
theorem transcendental_pi_axiomClean : Transcendental ℚ Real.pi :=
  transcendental_pi_of_subsetSumEsymm
    (fun n θ G hG hr j => subsetSum_esymm_rational n θ G hG hr j)

end LeanFormalizations.Transcendence

end
-- END SOURCE LeanPaper/ExternalPi/PiTranscendental.lean

-- BEGIN SOURCE Shakatol.lean
section

/-!
# SHAKATOL — odd-zeta transcendence alternative

The public integer-indexed theorem is `Shakatol.SHAKATOL`.
The slope proof uses the reflection formula near the negative even integer.
The arithmetic argument imports Lindemann's theorem from the pinned π proof.
-/

open Filter
open scoped Topology

namespace Shakatol

local notation "πc" => (Real.pi : ℂ)

private theorem reflection_conditions (z : ℂ) (hz : z.re < 0) :
    (∀ n : ℕ, 1 - z ≠ -(n : ℂ)) ∧ (1 - z ≠ 1) := by
  constructor
  · intro n h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  · intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith

/-- Slope at each negative even integer, from the functional equation on a neighborhood. -/
theorem zeta_slope (k : ℕ) (hk : 0 < k) :
    deriv riemannZeta (-(2 * (k : ℂ))) =
      (-1 : ℂ)^k * ((2 * k).factorial : ℂ) * riemannZeta (2 * (k : ℂ) + 1) /
        (2 * (2 * πc)^(2 * k)) := by
  let w : ℂ := -(2 * (k : ℂ))
  let H : ℂ → ℂ := fun z =>
    2 * (2 * πc)^(z - 1) * Complex.Gamma (1 - z) * riemannZeta (1 - z)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : w.re < 0 := by
    norm_num [w, Complex.mul_re] <;> linarith
  have hpi : πc ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbase : (2 * πc) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have germ : riemannZeta =ᶠ[𝓝 w] (fun z => H z * Complex.sin ((πc / 2) * z)) := by
    have hn : ∀ᶠ z : ℂ in 𝓝 w, z.re < 0 := Complex.continuous_re.tendsto w (gt_mem_nhds hw)
    filter_upwards [hn] with z hz
    obtain ⟨hnat, hone⟩ := reflection_conditions z hz
    have hf := riemannZeta_one_sub hnat hone
    rw [show (1 : ℂ) - (1 - z) = z by ring,
        show -(1 - z) = z - 1 by ring,
        show πc * (1 - z) / 2 = πc / 2 - (πc / 2) * z by ring,
        Complex.cos_pi_div_two_sub] at hf
    calc
      riemannZeta z = _ := hf
      _ = H z * Complex.sin ((πc / 2) * z) := by dsimp only [H]; ring
  obtain ⟨hnat, hone⟩ := reflection_conditions w hw
  have hsub : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w := by fun_prop
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 * πc)^(z - 1)) w := by
    apply DifferentiableAt.const_cpow _ (Or.inl hbase)
    fun_prop
  have hG : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) w :=
    (Complex.differentiableAt_Gamma _ hnat).comp w hsub
  have hZ : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (1 - z)) w :=
    (differentiableAt_riemannZeta hone).comp w hsub
  have hH : DifferentiableAt ℂ H w := by
    dsimp only [H]
    exact (((differentiableAt_const (2 : ℂ)).mul hpow).mul hG).mul hZ
  have hlin : HasDerivAt (fun z : ℂ => (πc / 2) * z) (πc / 2) w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul (πc / 2)
  have harg : (πc / 2) * w = -((k : ℂ) * πc) := by dsimp only [w]; ring
  have hs : Complex.sin ((πc / 2) * w) = 0 := by
    rw [harg, Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero]
  have hc : Complex.cos ((πc / 2) * w) = (-1 : ℂ)^k := by
    rw [harg, Complex.cos_neg]
    simpa only [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] using
      congrArg Complex.ofReal (Real.cos_nat_mul_pi k)
  have hd := ((hH.hasDerivAt.mul hlin.csin).congr_of_eventuallyEq germ).deriv
  have hexp : w - 1 = -((2 * k + 1 : ℕ) : ℂ) := by dsimp only [w]; push_cast; ring
  have href : 1 - w = ((2 * k : ℕ) : ℂ) + 1 := by dsimp only [w]; push_cast; ring
  change deriv riemannZeta w = _
  calc
    deriv riemannZeta w = H w * ((-1 : ℂ)^k * (πc / 2)) := by
      simpa only [hs, hc, mul_zero, zero_add] using hd
    _ = _ := by
      dsimp only [H]
      rw [hexp, Complex.cpow_neg, Complex.cpow_natCast, pow_succ, href,
        Complex.Gamma_nat_eq_factorial]
      push_cast
      field_simp [hbase, hpi] <;> ring

/-- Arithmetic consequence of the quotient identity at a trivial zero. -/
theorem alternative_of_quotient {z d : ℂ} {n : ℕ} (hn : 0 < n)
    (q : ℚ) (hq : q ≠ 0)
    (hr : z / d = (q : ℂ) * (Real.pi : ℂ) ^ n) :
    Transcendental ℚ z ∨ Transcendental ℚ d := by
  have hp : Transcendental ℚ (Real.pi : ℂ) :=
    (transcendental_algebraMap_iff (R := ℚ)
      (algebraMap ℝ ℂ).injective).2
      LeanFormalizations.Transcendence.transcendental_pi_axiomClean
  by_cases hz : IsAlgebraic ℚ z
  · right
    intro hd
    have hquot : IsAlgebraic ℚ (z / d) := by
      simpa only [div_eq_mul_inv] using hz.mul hd.inv
    rw [hr] at hquot
    have hcoeff : IsAlgebraic ℚ (q : ℂ) := isAlgebraic_algebraMap q
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    apply hp.pow hn
    simpa [← mul_assoc, hqC] using hcoeff.inv.mul hquot
  · exact Or.inl hz

/-- At odd weight 2k+1 the zeta value or the derivative at the
corresponding trivial zero is transcendental over the rationals. -/
theorem SHAKATOL_nat (k : ℕ) (hk : 0 < k) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1)) ∨
    Transcendental ℚ (deriv riemannZeta (-(2 * (k : ℂ)))) := by
  let z := riemannZeta (2 * (k : ℂ) + 1)
  let d := deriv riemannZeta (-(2 * (k : ℂ)))
  let p : ℂ := Real.pi
  let f : ℂ := (2 * k).factorial
  let a := (-1 : ℂ)^k * f
  let q : ℚ := (2 * (2 : ℚ) ^ (2*k)) / ((-1 : ℚ)^k * (2*k).factorial)
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hf : f ≠ 0 := by
    dsimp [f]
    exact_mod_cast Nat.factorial_ne_zero (2*k)
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hf
  have hden : 2 * (2*p)^(2*k) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hp))
  have hz : z ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have hr : (2*(k : ℂ)+1).re = 2*(k : ℝ)+1 := by simp [Complex.add_re, Complex.mul_re]
    rw [hr]
    linarith [show 0 < (k : ℝ) by exact_mod_cast hk]
  have hs : d = a*z / (2 * (2*p)^(2*k)) := zeta_slope k hk
  have hd : d ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha hz) hden
  have hmul := (eq_div_iff hden).mp hs
  have hq : q ≠ 0 := by
    dsimp [q]
    apply div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    exact_mod_cast Nat.factorial_ne_zero (2*k)
  have hc : (q : ℂ) = (2 * (2 : ℂ)^(2*k)) / a := by
    dsimp [q,a,f]
    push_cast <;> ring
  apply alternative_of_quotient (n := 2*k) (by omega) q hq
  change z / d = (q : ℂ) * p ^ (2*k)
  calc
    z / d = (2 * (2 : ℂ)^(2*k) * p^(2*k)) / a := by
      apply (div_eq_div_iff hd ha).2
      calc
        z*a = a*z := mul_comm _ _
        _ = d * (2 * (2*p)^(2*k)) := hmul.symm
        _ = (2 * (2 : ℂ)^(2*k) * p^(2*k)) * d := by rw [mul_pow]; ring
    _ = _ := by rw [hc]; ring

/-- The integer-indexed form of SHAKATOL (SK12 in the B-Tier proof). -/
theorem SHAKATOL (k : ℤ) (hk : 1 ≤ k) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1)) ∨
    Transcendental ℚ (deriv riemannZeta (-(2 * (k : ℂ)))) := by
  have hn : 0 < k.toNat := by omega
  have he : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have heC : (k.toNat : ℂ) = (k : ℂ) := by exact_mod_cast he
  simpa only [heC] using SHAKATOL_nat k.toNat hn

end Shakatol
end
-- END SOURCE Shakatol.lean
