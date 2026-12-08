import FRONTDOOR_SPECIALISATION_2.Endpoint_uncompiled
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-! Royal Court: prepared proof source, native verification pending. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open NumberTheory.FrontdoorSpecialisation2.Kings
open NumberTheory.Frontdoor
open scoped Cardinal BigOperators
universe u


def rcFamily (F : ℝ → DirichletLIndex → ℂ) (T : Set ℝ)
    (a : T × DirichletLIndex) : ℂ := F a.1.val a.2

def rcCoordinate (F : ℝ → DirichletLIndex → ℂ) (T : Set ℝ)
    (i : DirichletLIndex) (x : T) : ℂ := F x.val i

def rcGeneratedBy (K : Type u) [Field K] [Algebra K ℂ]
    {ι : Type} (f : ι → ℂ) : IntermediateField K ℂ :=
  IntermediateField.adjoin K (Set.range f)

def rcDegree (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (T : Set ℝ) : Cardinal.{0} :=
  Algebra.trdeg K (↥(rcGeneratedBy K (rcFamily F T)))

def rcArbitrarySpectrum (K : Type u) [Field K] [Algebra K ℂ]
    (F : ℝ → DirichletLIndex → ℂ) (P : Set ℝ) : Set Cardinal.{0} :=
  {d | ∃ T : Set ℝ, T ⊆ P ∧ rcDegree K F T = d}

def rcFullSpectrum : Set Cardinal.{0} :=
  {d | d = 0 ∨ Cardinal.aleph0 ≤ d ∧ d ≤ Cardinal.continuum}

def rcThreePointSpectrum : Set Cardinal.{0} :=
  {d | d = 0 ∨ d = Cardinal.aleph0 ∨ d = Cardinal.continuum}

def rcCH : Prop := (Cardinal.continuum : Cardinal.{0}) = ℵ₁

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
