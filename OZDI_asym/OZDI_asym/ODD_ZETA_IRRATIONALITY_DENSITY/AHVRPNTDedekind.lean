import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTOrders
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AHVRPNTTest
import TheEndOfRH.LiteratureRH.Descent.DedekindPackets

/-! Translate signed Dirichlet packet tests to the existing Dedekind
central balance condition. Only packets at candidate denominator zeros
need to pass. The agreement, equation and packet rows are explicit. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTDedekind
open LanglandsAssembly TheEndOfRH TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent
open ProviderRH08Dirichlet DirichletAllLevels DedekindPackets CanonicalProviders
open AHVRPNTTest AHVRPNTAtoms
variable {s : ℂ} {f : ℂ → ℂ}

def chars (P : ListData allLevels) : Fin P.n → PrimitiveDirichletFactor :=
  fun i => prim (P.L i)

theorem one (L : Label) (hs : s.re = (1:ℝ)/2) :
    meromorphicOrderAt (ProviderRH08Dirichlet.value L) s =
      ((mult (prim L) s.im : ℤ) : WithTop ℤ) := by
  have hi : InCriticalStrip s := by unfold InCriticalStrip; rw [hs]; norm_num
  rw [DirichletPrimitiveOrders.order L s hi]
  have hn : meromorphicOrderAt (prim L).value s ≠ ⊤ :=
    ProviderRH07.finiteOrder ProviderRH10.family (prim L) s hi
  exact (WithTop.coe_untop₀_of_ne_top hn).symm.trans
    (congrArg (fun z : ℤ => (z : WithTop ℤ)) (AHVRPNTOrders.primitive (prim L) hs))

private theorem sumCast {n : ℕ} (a : Fin n → ℤ) (S : Finset (Fin n)) :
    ((∑ i ∈ S, a i : ℤ) : WithTop ℤ) = ∑ i ∈ S, (a i : WithTop ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, WithTop.coe_add, ih]

theorem list_order (P : ListData allLevels) (hs : s.re = (1:ℝ)/2) :
    orders P s = ((∑ i, (mult (chars P i) s.im : ℤ) : ℤ) : WithTop ℤ) := by
  rw [sumCast]
  exact Finset.sum_congr rfl fun i _ => one (P.L i) hs

def factors (P : Packet allLevels f s) : Fin (P.num.n + P.den.n) → PrimitiveDirichletFactor :=
  Fin.append (chars P.num) (chars P.den)

def signs (P : Packet allLevels f s) : Fin (P.num.n + P.den.n) → ℤ :=
  Fin.append (fun _ : Fin P.num.n => 1) (fun _ : Fin P.den.n => -1)

theorem order (P : Packet allLevels f s) (hs : s.re = (1:ℝ)/2) :
    orders P.num s - orders P.den s = (mass (factors P) (signs P) s.im : WithTop ℤ) := by
  have he : AHVRPNTTest.mass (factors P) (signs P) s.im =
      (∑ i, (mult (chars P.num i) s.im : ℤ)) - (∑ i, (mult (chars P.den i) s.im : ℤ)) := by
    unfold AHVRPNTTest.mass
    rw [Fin.sum_univ_add]
    simp [factors, signs, Fin.append_left, Fin.append_right, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [list_order P.num hs, list_order P.den hs, he] <;> rfl

def Checks (R : Rows allLevels f) (r : Readout) : Prop :=
  ∀ (z : ℂ) (hl : 1 / 2 ≤ z.re) (hr : z.re < 1), z.re = 1 / 2 →
    (∃ i, allLevels.value ((R z hl hr).den.L i) z = 0) →
      Test (factors (R z hl hr)) (signs (R z hl hr)) r

theorem balance (R : Rows allLevels f) {r : Readout}
    (h : ∀ z hl hr, Reconstruct (factors (R z hl hr)) r) (ht : Checks R r) :
    Balance R := by
  intro z hl hr he hd
  rw [order (R z hl hr) he, ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact (criterion _ _ (h z hl hr)).mpr (ht z hl hr he hd) z.im

variable {K : Type} [Field K] [NumberField K]

theorem field (e : DedekindEdge.Agrees K f) (hm : ∀ z, MeromorphicAt f z)
    (eq : DedekindGamma.Equation K f) (F : RHFamilyData) (R : Rows allLevels f)
    (h : AHVR.ArithmeticHilbertVectorResolvent)
    (tests : Checks R sharp ∨ Checks R moments)
    (hu : UNIVERSAL_RH (root F)) : DedekindFieldRH K := by
  refine DedekindPackets.field e hm eq F (DirichletAllLevels.provider F).cover R ?_ hu
  rcases tests with ht | ht
  · exact balance R (fun _ _ _ => sharp_limit _ h) ht
  · exact balance R (fun _ _ _ => moments_limit _ h) ht

#print axioms list_order
#print axioms order
#print axioms balance
#print axioms field
end Secondgen.Admission.OddURH.AHVRPNTDedekind
