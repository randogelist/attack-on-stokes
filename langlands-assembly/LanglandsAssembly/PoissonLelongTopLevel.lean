import LanglandsAssembly.PoissonLelongCore
import LanglandsAssembly.PotentiallyATierableUniversalClosure

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace LanglandsAssembly
namespace PoissonLelongTopLevel

/-!
Top-level PLSI assembly over the exact existing Langlands/Universal families.
The copied PLSI core is a conditional distributional harness. No new axioms
are declared here. Global normalization, analytic providers, family coverage,
and the optional global-to-local domination are explicit external obligations.
Local Euler-factor zero geometry is proved from finite complex Satake data,
not stored as an RH or Ramanujan premise.
-/

/-- Exact two-sided zero readout for a centered entire normalization. -/
structure GlobalPLSIAdapter {ι : Type} (Z : ι → ℂ → Prop) where
  data : ι → PoissonLelong.Datum
  analytic : ∀ i, PoissonLelong.AnalyticProviders (data i)
  zero_readout : ∀ i ρ, Z i ρ → (data i).F (PoissonLelong.center ρ) = 0
  no_extra_zeros : ∀ i z, (data i).F z = 0 →
    ∃ ρ : ℂ, Z i ρ ∧ z = PoissonLelong.center ρ

def GlobalConservation {ι : Type} {Z : ι → ℂ → Prop}
    (G : GlobalPLSIAdapter Z) : Prop :=
  ∀ i, PoissonLelong.SpectralConservation (G.data i)

theorem GLOBAL_PLSI_IDENTITY {ι : Type} {Z : ι → ℂ → Prop}
    (G : GlobalPLSIAdapter Z) :
    ∀ i, PoissonLelong.PLSI (G.data i) :=
  fun i => PoissonLelong.POISSON_LELONG_SPECTRAL_IDENTITY (G.data i) (G.analytic i)

theorem GLOBAL_PLSI_CONSERVATION_IFF_ZERO_LINE {ι : Type}
    {Z : ι → ℂ → Prop} (G : GlobalPLSIAdapter Z) :
    GlobalConservation G ↔ (∀ i ρ, Z i ρ → ρ.re = (1 : ℝ) / 2) := by
  constructor
  · intro h i ρ hρ
    have hc := (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE
      (G.data i) (G.analytic i)).mp (h i)
      (PoissonLelong.center ρ) (G.zero_readout i ρ hρ)
    change ρ.re - (1 : ℝ) / 2 = 0 at hc
    linarith
  · intro h i
    apply (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE
      (G.data i) (G.analytic i)).mpr
    intro z hz
    obtain ⟨ρ, hρ, he⟩ := G.no_extra_zeros i z hz
    rw [he]
    change ρ.re - (1 : ℝ) / 2 = 0
    rw [h i ρ hρ, sub_self]

theorem PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    (F : LanglandsFamily) (G : GlobalPLSIAdapter F.nontrivialZero) :
    GlobalConservation G ↔ GRAND_RH_PLUS F :=
  GLOBAL_PLSI_CONSERVATION_IFF_ZERO_LINE G

theorem PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
    (U : UniversalCompletedLFamily) (G : GlobalPLSIAdapter U.nontrivialZero) :
    GlobalConservation G ↔ UNIVERSAL_RH_PLUS U :=
  GLOBAL_PLSI_CONSERVATION_IFF_ZERO_LINE G

/-- Finite unramified Satake data. Rank, residue cardinality and nonzero
parameters are actual data, not a proposition asserting temperedness. -/
structure SatakeDatum where
  rank : ℕ
  rank_pos : 0 < rank
  q : ℝ
  q_gt_one : 1 < q
  alpha : Fin rank → ℂ
  alpha_ne_zero : ∀ j, alpha j ≠ 0

def satakeExponent (S : SatakeDatum) (z : ℂ) : ℂ :=
  (Real.log S.q : ℂ) * z

/-- Inverse unramified Euler factor, with the local (unshifted) variable z. -/
def satakeEulerFactor (S : SatakeDatum) (z : ℂ) : ℂ :=
  ∏ j : Fin S.rank, (1 - S.alpha j * Complex.exp (-satakeExponent S z))

def SatakeRamanujan (S : SatakeDatum) : Prop :=
  ∀ j : Fin S.rank, ‖S.alpha j‖ = 1

/-- Exact factor-zero readout, including repeated Satake parameters. -/
theorem SATAKE_EULER_ZERO_IFF_EXPONENT (S : SatakeDatum) (z : ℂ) :
    satakeEulerFactor S z = 0 ↔
      ∃ j : Fin S.rank, S.alpha j = Complex.exp (satakeExponent S z) := by
  classical
  unfold satakeEulerFactor
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    have hmul : (1 : ℂ) =
        S.alpha j * Complex.exp (-satakeExponent S z) := sub_eq_zero.mp hj
    have hcancel : Complex.exp (-satakeExponent S z) *
        Complex.exp (satakeExponent S z) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    refine ⟨j, ?_⟩
    calc
      S.alpha j = S.alpha j * 1 := (mul_one _).symm
      _ = S.alpha j * (Complex.exp (-satakeExponent S z) *
          Complex.exp (satakeExponent S z)) :=
        congrArg (fun x : ℂ => S.alpha j * x) hcancel.symm
      _ = (S.alpha j * Complex.exp (-satakeExponent S z)) *
          Complex.exp (satakeExponent S z) := (mul_assoc _ _ _).symm
      _ = Complex.exp (satakeExponent S z) := by rw [← hmul, one_mul]
  · rintro ⟨j, hj⟩
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, sub_self]

/-- Every nonzero parameter produces a genuine zero of the Euler factor. -/
theorem SATAKE_PARAMETER_HAS_EULER_ZERO (S : SatakeDatum) (j : Fin S.rank) :
    ∃ z : ℂ, satakeEulerFactor S z = 0 ∧
      S.alpha j = Complex.exp (satakeExponent S z) := by
  have hc : (Real.log S.q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos S.q_gt_one))
  let z : ℂ := Complex.log (S.alpha j) / (Real.log S.q : ℂ)
  have he : satakeExponent S z = Complex.log (S.alpha j) := by
    dsimp [satakeExponent, z]
    field_simp [hc] <;> ring
  have hj : S.alpha j = Complex.exp (satakeExponent S z) := by
    rw [he, Complex.exp_log (S.alpha_ne_zero j)]
  exact ⟨z, (SATAKE_EULER_ZERO_IFF_EXPONENT S z).mpr ⟨j, hj⟩, hj⟩

theorem SATAKE_NORM_OF_EXPONENT (S : SatakeDatum) (j : Fin S.rank)
    (z : ℂ) (h : S.alpha j = Complex.exp (satakeExponent S z)) :
    ‖S.alpha j‖ = Real.exp (Real.log S.q * z.re) := by
  simpa [satakeExponent, Complex.norm_exp, Complex.mul_re] using
    congrArg (fun x : ℂ => ‖x‖) h

/-- The finite-dimensional Satake-to-zero-line equivalence, with no
analytic PLSI provider and no RH premise. -/
theorem SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN (S : SatakeDatum) :
    (∀ z : ℂ, satakeEulerFactor S z = 0 → z.re = 0) ↔
      SatakeRamanujan S := by
  constructor
  · intro h j
    obtain ⟨z, hz, hj⟩ := SATAKE_PARAMETER_HAS_EULER_ZERO S j
    rw [SATAKE_NORM_OF_EXPONENT S j z hj, h z hz, mul_zero, Real.exp_zero]
  · intro h z hz
    obtain ⟨j, hj⟩ := (SATAKE_EULER_ZERO_IFF_EXPONENT S z).mp hz
    have hExp : Real.exp (Real.log S.q * z.re) = 1 :=
      (SATAKE_NORM_OF_EXPONENT S j z hj).symm.trans (h j)
    have hzero : Real.log S.q * z.re = 0 := by
      simpa only [Real.log_exp, Real.log_one] using (congrArg Real.log hExp)
    exact (mul_eq_zero.mp hzero).resolve_left
      (ne_of_gt (Real.log_pos S.q_gt_one))

/-- The only local analytic input is the genuine PLSI provider for the
specified inverse Euler factor. Its reflection condition must be supplied
from the actual local unitary/contragredient data. -/
structure SatakePLSIAdapter (S : SatakeDatum) where
  data : PoissonLelong.Datum
  analytic : PoissonLelong.AnalyticProviders data
  function_eq : ∀ z, data.F z = satakeEulerFactor S z

theorem PLSI_LOCAL_SATAKE_IDENTITY (S : SatakeDatum) (L : SatakePLSIAdapter S) :
    PoissonLelong.PLSI L.data :=
  PoissonLelong.POISSON_LELONG_SPECTRAL_IDENTITY L.data L.analytic

theorem PLSI_LOCAL_CONSERVATION_IFF_RAMANUJAN
    (S : SatakeDatum) (L : SatakePLSIAdapter S) :
    PoissonLelong.SpectralConservation L.data ↔ SatakeRamanujan S := by
  refine (PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE
    L.data L.analytic).trans ?_
  constructor
  · intro h
    apply (SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN S).mp
    intro z hz
    exact h z ((L.function_eq z).trans hz)
  · intro h z hz
    exact (SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN S).mpr h z
      ((L.function_eq z).symm.trans hz)

/-- The indexing type must be supplied with actual coverage of all requested
unramified finite automorphic places before an all-GL claim is licensed. -/
def RAMANUJAN_GL {V : Type} (S : V → SatakeDatum) : Prop :=
  ∀ v, SatakeRamanujan (S v)

def LocalConservation {V : Type} {S : V → SatakeDatum}
    (L : ∀ v, SatakePLSIAdapter (S v)) : Prop :=
  ∀ v, PoissonLelong.SpectralConservation (L v).data

theorem PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL
    {V : Type} (S : V → SatakeDatum) (L : ∀ v, SatakePLSIAdapter (S v)) :
    LocalConservation L ↔ RAMANUJAN_GL S := by
  constructor
  · intro h v
    exact (PLSI_LOCAL_CONSERVATION_IFF_RAMANUJAN (S v) (L v)).mp (h v)
  · intro h v
    exact (PLSI_LOCAL_CONSERVATION_IFF_RAMANUJAN (S v) (L v)).mpr (h v)

/-- Grand RH and finite unramified Ramanujan are the two distinct
conservation conditions. This equivalence asserts neither condition. -/
def GLOBAL_LOCAL_PLSI_CONSERVATION
    {F : LanglandsFamily} {V : Type} {S : V → SatakeDatum}
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v)) : Prop :=
  GlobalConservation G ∧ LocalConservation L

theorem GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v)) :
    GLOBAL_LOCAL_PLSI_CONSERVATION G L ↔ GRAND_RH_PLUS F ∧ RAMANUJAN_GL S := by
  constructor
  · intro h
    exact ⟨(PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G).mp h.1,
      (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL S L).mp h.2⟩
  · intro h
    exact ⟨(PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G).mpr h.1,
      (PLSI_LOCAL_FAMILY_CONSERVATION_IFF_RAMANUJAN_GL S L).mpr h.2⟩

/-- Sufficient open global-to-local bridge: dominate each local real
displacement by a genuine global zero displacement. This is a proposed
research condition, not a known functorial transfer or an established theorem. -/
structure LocalZeroDomination (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum) : Prop where
  dominate : ∀ v z, satakeEulerFactor (S v) z = 0 →
    ∃ D : F.Datum, ∃ ρ : ℂ, F.nontrivialZero D ρ ∧
      |z.re| ≤ |ρ.re - (1 : ℝ) / 2|

theorem GRAND_RH_TO_RAMANUJAN_OF_LOCAL_ZERO_DOMINATION
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (B : LocalZeroDomination F S) (h : GRAND_RH_PLUS F) :
    RAMANUJAN_GL S := by
  intro v
  apply (SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN (S v)).mp
  intro z hz
  obtain ⟨D, ρ, hρ, hd⟩ := B.dominate v z hz
  have hle : |z.re| ≤ 0 := by simpa [h D ρ hρ] using hd
  have hp := le_abs_self z.re
  have hn := neg_le_abs z.re
  linarith

/-- An independent arithmetic amplification criterion: if a cofinal set
of power degrees has a uniform logarithmic-displacement bound then all
parameters are tempered. Actual compatible transfers and their bounds
remain separate arithmetic inputs. -/
theorem RAMANUJAN_OF_COFINAL_POWER_DISPLACEMENT_BOUND
    (S : SatakeDatum) (C : ℝ)
    (h : ∀ R : ℝ, ∃ m : ℕ, R < (m : ℝ) ∧
      ∀ j : Fin S.rank, (m : ℝ) * |Real.log ‖S.alpha j‖| ≤ C) :
    SatakeRamanujan S := by
  intro j
  have hn : 0 < ‖S.alpha j‖ := norm_pos_iff.mpr (S.alpha_ne_zero j)
  have hlog : Real.log ‖S.alpha j‖ = 0 := by
    by_contra hne
    have hp : 0 < |Real.log ‖S.alpha j‖| := abs_pos.mpr hne
    obtain ⟨m, hm, hb⟩ := h (C / |Real.log ‖S.alpha j‖|)
    exact (not_lt_of_ge (hb j)) ((div_lt_iff₀ hp).mp hm)
  have he := Real.exp_log hn
  rw [hlog, Real.exp_zero] at he
  exact he.symm

/-- Full conditional skeleton on the existing project's precise family
and forward-condition types. Dedekind RH and global-to-local domination
are visible premises; neither Grand RH nor Ramanujan is assumed directly. -/
theorem PLSI_TOP_LEVEL_CONDITIONAL_FORMAL_CLOSURE
    {A : ATierGrandRHStructural.IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.ConditionalFormalClosureConditions A)
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter C.langlandsFamily.nontrivialZero)
    (U : GlobalPLSIAdapter C.universalFamily.nontrivialZero)
    (L : ∀ v, SatakePLSIAdapter (S v))
    (B : LocalZeroDomination C.langlandsFamily S)
    (hD : DEDEKIND_RH C.dedekindFamily) :
    UNIVERSAL_RH_PLUS C.universalFamily ∧ GRAND_RH_PLUS C.langlandsFamily ∧
      RAMANUJAN_GL S ∧ GlobalConservation U ∧
      GLOBAL_LOCAL_PLSI_CONSERVATION G L := by
  have hg := PotentiallyATierableUniversalClosure.DEDEKIND_RH_TO_GRAND_RH_PLUS_OF_FORWARD_CONDITIONS C hD
  have hu := PotentiallyATierableUniversalClosure.GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS_OF_FORWARD_CONDITIONS C hg
  have hr := GRAND_RH_TO_RAMANUJAN_OF_LOCAL_ZERO_DOMINATION C.langlandsFamily S B hg
  exact ⟨hu, hg, hr,
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH C.universalFamily U).mpr hu,
    (GLOBAL_LOCAL_PLSI_CONSERVATION_IFF_GRAND_RH_AND_RAMANUJAN
      C.langlandsFamily S G L).mpr ⟨hg, hr⟩⟩

end PoissonLelongTopLevel
end LanglandsAssembly
