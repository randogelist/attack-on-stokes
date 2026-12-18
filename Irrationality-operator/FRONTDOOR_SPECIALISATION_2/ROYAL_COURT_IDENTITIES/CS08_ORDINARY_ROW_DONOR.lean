import FDSP2_HYPERTRANSCENDENCE.Spine.Family
import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Frontdoor.NativeArithmetic

/-!
# CS08 ordinary-row donor

The coefficient-row independence needed by CS08 is a direct restriction
of FDSP2's existing prime_rows_independent theorem to its ordinary-row
summand. This file isolates that bridge, with no new arithmetic axiom.

Prepared source candidate. Native compilation remains pending.
-/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.Frontdoor
open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Hyper

/-- The ordinary row labels needed after fixing the t-derivative order q. -/
abbrev CS08OrdinaryIndex := DirichletLIndex × ℕ

/-- The q-fixed enhanced coordinate (χ,k,m) corresponds to the ordinary
FDSP2 row with shift h=2k+3 and s-derivative order m. -/
def cs08Ordinary (i : CS08OrdinaryIndex) : Ordinary where
  χ := i.1.primitive
  h := ((2 * i.1.weight + 3 : ℕ) : ℂ)
  m := i.2

def cs08OrdinaryRow (i : CS08OrdinaryIndex) : Row :=
  Sum.inr (cs08Ordinary i)

/-- Distinct (primitive character, odd-weight parameter, derivative order)
labels give distinct ordinary rows. -/
theorem cs08OrdinaryRow_injective :
    Function.Injective cs08OrdinaryRow := by
  intro a b hab
  cases a with
  | mk ia ma =>
    cases b with
    | mk ib mb =>
      have hOrd : cs08Ordinary (ia, ma) = cs08Ordinary (ib, mb) :=
        Sum.inr.inj hab
      have hχ := congrArg Ordinary.χ hOrd
      have hm := congrArg Ordinary.m hOrd
      have hh := congrArg Ordinary.h hOrd
      have hprim : ia.primitive = ib.primitive := hχ
      have hweight : ia.weight = ib.weight := by
        have hnat : (2 * ia.weight + 3 : ℕ) =
            (2 * ib.weight + 3 : ℕ) := by
          exact_mod_cast hh
        omega
      have hIndex : ia = ib := by
        cases ia with
        | mk χa ka hka =>
          cases ib with
          | mk χb kb hkb =>
            simp_all
      have hPair : (ia, ma) = (ib, mb) := by
        simp [hIndex, hm]
      exact hPair

/-- The all-ones FRONTDOOR code is admissible for every 0≤σ≤1.
Only the lower alphabet bound is needed. -/
theorem cs08_one_code_admissible
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) :
    Admissible b σ (fun _ => 1) := by
  intro n
  constructor
  · norm_num
  · have hAlpha :=
      alphabet_ge_two_of_cutoff b σ n (cubic_cutoff b hb n)
    omega

/-- The ordinary FDSP2 coefficient rows required by CS08 are linearly
independent on primes. This is exactly the ordinary summand of the
existing prime-row theorem; the fixed untwisted multiplier is immaterial
on ordinary rows. -/
theorem cs08_ordinary_prime_rows_independent
    (b : ℕ) (σ : ℝ) (hb : 2 ≤ b) :
    LinearIndependent ℂ
      (fun i : CS08OrdinaryIndex =>
        fun p : Nat.Primes => ordinaryCoeff (cs08Ordinary i) p.val) := by
  let c : ℕ → ℕ := fun _ => 1
  have hc : Admissible b σ c := by
    simpa only [c] using cs08_one_code_admissible b σ hb
  have hRows := prime_rows_independent untwisted hb hc
  have hSub := hRows.comp cs08OrdinaryRow cs08OrdinaryRow_injective
  simpa [cs08OrdinaryRow, cs08Ordinary, twistedRow, rowCoeff,
    untwisted, ordinaryCoeff] using hSub

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt

end
