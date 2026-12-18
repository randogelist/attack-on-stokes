import FDSN_OZDI_PRIME_LIFT.PrimeLift
import FDSN_ARITHMETICS.Spine.FDSP2Application

/-!
# Exact FDSP2 prime-row slice for the OZDI coordinates

The full FDSP2 theorem proves prime-row independence for twistedRow.
This file restricts that theorem to the jet subfamily
  h = 2*k+3, t=t₀>0, m=m, l=0, untwisted twist.

The remaining coefficient identity is stated separately. It must be
checked against the exact complex-log/cpow conventions before the
selected FDSP2 rows are identified with the OZDI rows.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.FDSP2PrimeRowSlice

open NumberTheory.FrontdoorSpecialisation2.Hyper
open NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics
open FDSNOZDIPrimeLift
open CX01OZDI


/-- Pointwise common-factor transfer for prime-indexed row families. -/
theorem linearIndependent_of_common_prime_factor
    {ι : Type*} {P : Type*}
    (w : P → ℂ) (f : ι → P → ℂ)
    (h : LinearIndependent ℂ (fun i p => w p * f i p)) :
    LinearIndependent ℂ (fun i p => f i p) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc i hi
  apply (linearIndependent_iff'.mp h s c ?_) i hi
  funext p
  have hp := congrFun hc p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  calc
    (∑ j ∈ s, c j * (w p * f j p))
        = ∑ j ∈ s, w p * (c j * f j p) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = w p * ∑ j ∈ s, c j * f j p := by rw [Finset.mul_sum]
    _ = 0 := by rw [hp]; simp

/-- The selected positive-dilation jet carrying OZDI index (k,m). -/
def ozdiJet (t₀ : ℝ) (ht₀ : 0 < t₀) (i : Index) : Jet where
  h := (2 * i.1 + 3 : ℕ)
  t := t₀
  ht := ht₀
  m := i.2
  l := 0

/-- Embedding of OZDI indices into the FDSP2 mixed-jet row family. -/
def ozdiJetRow (t₀ : ℝ) (ht₀ : 0 < t₀) (i : Index) : Row :=
  Sum.inl (ozdiJet t₀ ht₀ i)

/-- The selected jet embedding is injective. -/
theorem ozdiJetRow_injective (t₀ : ℝ) (ht₀ : 0 < t₀) :
    Function.Injective (ozdiJetRow t₀ ht₀) := by
  intro i j h
  have hj : ozdiJet t₀ ht₀ i = ozdiJet t₀ ht₀ j :=
    Sum.inl.inj h
  have hm : i.2 = j.2 := congrArg Jet.m hj
  have hkC :
      ((2 * i.1 + 3 : ℕ) : ℂ) = ((2 * j.1 + 3 : ℕ) : ℂ) :=
    congrArg Jet.h hj
  have hk : 2 * i.1 + 3 = 2 * j.1 + 3 := by exact_mod_cast hkC
  exact Prod.ext (by omega) hm

/-- The existing FDSP2/FDSN theorem, restricted to the exact OZDI
coordinate slice. This is a theorem, not an added CX. -/
theorem fdsp2_ozdi_deformed_rows_independent
    (b : ℕ) (σ : ℝ) (c : ℕ → ℕ)
    (hb : 2 ≤ b) (hc : Admissible b σ c)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    LinearIndependent ℂ
      (fun i (p : Nat.Primes) =>
        twistedRow untwisted b c (ozdiJetRow t₀ ht₀ i) p.val) := by
  exact
    (FDSN_ARITHMETICS_FDSP2_PRIME_ROWS untwisted hb hc).comp
      (ozdiJetRow t₀ ht₀)
      (ozdiJetRow_injective t₀ ht₀)

/-- Exact coefficient identity still to be discharged by unfolding
mixedCoeff, twistedCoeff, and ozdiArithmeticRow.

It records the common-factor form needed for the transfer. -/
def SelectedSliceWeightIdentity
    (b : ℕ) (c : ℕ → ℕ) (t₀ : ℝ) : Prop :=
  ∀ (ht₀ : 0 < t₀) (i : Index) (p : Nat.Primes),
    twistedRow untwisted b c (ozdiJetRow t₀ ht₀ i) p.val =
      weightFunction b c ((t₀ : ℂ) / (p.val : ℂ)^2) *
        ozdiArithmeticRow i p.val

/-- Once the exact selected-slice coefficient identity is established,
the generic common-factor lemma transfers FDSP2 independence to the
ordinary OZDI prime rows. -/
theorem ozdi_prime_rows_independent_of_fdsp2_slice
    (b : ℕ) (σ : ℝ) (c : ℕ → ℕ)
    (hb : 2 ≤ b) (hc : Admissible b σ c)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hWeight : SelectedSliceWeightIdentity b c t₀) :
    PrimeRowsIndependent := by
  let w : Nat.Primes → ℂ :=
    fun p => weightFunction b c ((t₀ : ℂ) / (p.val : ℂ)^2)
  have hRows := fdsp2_ozdi_deformed_rows_independent b σ c hb hc t₀ ht₀
  have hCommon :
      ∀ i p,
        twistedRow untwisted b c (ozdiJetRow t₀ ht₀ i) p.val =
          w p * ozdiArithmeticRow i p.val := by
    intro i p
    exact hWeight ht₀ i p
  have hOrdinary :=
    linearIndependent_of_common_prime_factor w
      (fun i p => ozdiArithmeticRow i p.val) (by
        have heq :
            (fun i p => twistedRow untwisted b c
              (ozdiJetRow t₀ ht₀ i) p.val) =
            (fun i p => w p * ozdiArithmeticRow i p.val) := by
          funext i p
          exact hCommon i p
        rw [← heq]
        exact hRows)
  exact hOrdinary

#check fdsp2_ozdi_deformed_rows_independent
#check SelectedSliceWeightIdentity
#check ozdi_prime_rows_independent_of_fdsp2_slice

#print axioms fdsp2_ozdi_deformed_rows_independent
#print axioms ozdi_prime_rows_independent_of_fdsp2_slice

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure
