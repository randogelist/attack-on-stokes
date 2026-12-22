import AHVRPrimeMoments
import TheEndOfRH.LiteratureRH.Descent.DirichletPrimitiveOrders
import Mathlib.Topology.UrysohnsLemma

/-! A common compact test for a finite collection of primitive characters.
The test is constructed before taking any prime limit. Its support
may depend on the packet and the ordinate, never on the prime cutoff. -/
set_option autoImplicit false
noncomputable section
namespace Secondgen.Admission.OddURH.AHVRPNTAtoms
open Filter Set LanglandsAssembly TheEndOfRH AHVR.PrimeReconstruction
open scoped Topology CompactlySupported

def mult (D : PrimitiveDirichletFactor) (t : ℝ) : ℕ :=
  letI := D.nonzero
  multiplicity D.character t

def packetCount (D : PrimitiveDirichletFactor) (f : C_c(ℝ, ℝ)) : ℝ :=
  letI := D.nonzero
  zeroStatistic D.character f

def moments (D : PrimitiveDirichletFactor) (X : ℕ) (f : C_c(ℝ, ℝ)) : ℝ :=
  letI := D.nonzero
  weightedStatistic (fun t => (primeMomentResponse D.character (width X) t).re) f

theorem finite_local (D : PrimitiveDirichletFactor) (t : ℝ) :
    {u : ℝ | u ∈ Icc (t-1) (t+1) ∧ mult D u ≠ 0}.Finite := by
  letI := D.nonzero
  apply (finite_zeros_on_compact D.character (isCompact_Icc (a := t-1) (b := t+1))).subset
  rintro u ⟨hu,hn⟩
  exact ⟨hu,(multiplicity_pos_iff D.character u).mp (Nat.pos_of_ne_zero hn)⟩

variable {n : ℕ} (D : Fin n → PrimitiveDirichletFactor) (t : ℝ)

def Isolates (f : C_c(ℝ, ℝ)) : Prop :=
  f t = 1 ∧ ∀ i u, u ≠ t → mult (D i) u ≠ 0 → f u = 0

theorem isolate : ∃ f : C_c(ℝ, ℝ), Isolates D t f ∧ ∀ x, f x ∈ Icc 0 1 := by
  let S := ⋃ i, {u : ℝ | u ∈ Icc (t-1) (t+1) ∧ mult (D i) u ≠ 0}
  have hS : S.Finite := Set.finite_iUnion (fun i => finite_local (D i) t)
  let V := Ioo (t-1) (t+1) ∩ (S \ {t})ᶜ
  have hv : IsOpen V := isOpen_Ioo.inter (hS.sdiff.isClosed.isOpen_compl)
  have ht : {t} ⊆ V := singleton_subset_iff.mpr (by simp [V])
  obtain ⟨g,hg,hc,hs,hb⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hv ht
  refine ⟨⟨g,hc⟩, ⟨hg (mem_singleton t), ?_⟩, hb⟩
  intro i u hut hm
  by_contra hn
  have hu : u ∈ V := hs (subset_tsupport (g : ℝ → ℝ) hn)
  exact hu.2 ⟨mem_iUnion.mpr ⟨i, Ioo_subset_Icc_self hu.1, hm⟩, hut⟩

theorem atom {f : C_c(ℝ, ℝ)} (hf : Isolates D t f) (i : Fin n) :
    packetCount (D i) f = (mult (D i) t : ℝ) := by
  change (∑' u : ℝ, (mult (D i) u : ℝ) * f u) = _
  rw [tsum_eq_single t, hf.1, mul_one]
  intro u hu
  by_cases hm : mult (D i) u = 0
  · simp [hm]
  · rw [hf.2 i u hu hm, mul_zero]

theorem moment_limit (h : AHVR.ArithmeticHilbertVectorResolvent)
    (F : PrimitiveDirichletFactor) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X => moments F X f) atTop (𝓝 (packetCount F f)) := by
  letI := F.nonzero
  exact AHVR.zeroCountingMeasure_from_primePowerMoments h F.character F.primitive f

#print axioms isolate
#print axioms atom
#print axioms moment_limit
end Secondgen.Admission.OddURH.AHVRPNTAtoms
