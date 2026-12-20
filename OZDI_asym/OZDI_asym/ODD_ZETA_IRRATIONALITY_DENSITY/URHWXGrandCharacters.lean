import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPresentation

/-!
# WX-04 for character products and the remaining selected objects

A character presentation supplies its own growth proof. The mixed
construction accepts a separate product with order control at any
other index. Reuse of the selected statistic requires an ordered
comparison at every index, including those presented by characters.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

/-- The marked family at all positive levels. Both arithmetic readings
use the primitive conductor, including when the supplied level is larger. -/
def characterReadout (T : WX01.DirichletTwist) :
    AxisReadout (WX01.twistedCharacters.marked.nontrivialZero T) oddAnchor
      (characterTerm T).slope (arithmetic (characterTerm T).data.stat) := by
  have he : WX01.twistedCharacters.marked.nontrivialZero T = characterMarks T :=
    funext (fun s => propext (CharacterPresentation.term_iff T s).symm)
  rw [he]
  exact Primitive.readout T.primitive T.shift

namespace CharacterPresentation

variable {Z : ℂ → Prop} (P : CharacterPresentation Z)

def entry (i : Fin P.count) := characterTerm (P.term i)

theorem bound (i : Fin P.count) : Envelope (P.entry i).value :=
  Envelope.twist (P.term i).primitive (P.term i).shift

def object : Completed Z := Completed.prod P.entry P.marks

theorem order : P.object.OrderBound := Completed.prod_order P.entry P.marks P.bound

def readout : AxisReadout Z oddAnchor P.object.slope (arithmetic P.object.data.stat) :=
  P.object.model P.order

theorem atom (z : ℂ) :
    P.object.completion.divisor {(z.re, z.im)} =
      ∑ i, (P.entry i).completion.divisor {(z.re, z.im)} :=
  Completed.prod_atom P.entry P.marks z

theorem full (j : ℕ) : P.object.slope j = ∑ i, (P.entry i).slope j :=
  Completed.prod_slope P.entry P.marks P.bound j

theorem critical (j : ℕ) :
    arithmetic P.object.data.stat j = ∑ i, arithmetic (P.entry i).data.stat j :=
  Completed.prod_arithmetic P.entry P.marks P.bound j

def sum_readout : AxisReadout Z oddAnchor (fun j => ∑ i, (P.entry i).slope j)
    (fun j => ∑ i, arithmetic (P.entry i).data.stat j) := by
  rw [← funext P.full, ← funext P.critical]
  exact P.readout

/-- An arithmetic comparison can be made before assembling the product. -/
theorem sum_match {Q : Fin P.count → ℕ → TestFunction → ℝ}
    (h : ∀ i, OrderedMatch (Q i) (P.entry i).data.stat) :
    OrderedMatch (fun X u => ∑ i, Q i X u) P.object.data.stat :=
  Completed.prod_match P.entry P.marks P.bound h

end CharacterPresentation

namespace Primitive

theorem all_marks_iff :
    (∀ (d : PrimitiveDirichletFactor) (t : ℝ) (s : ℂ),
      WX01.twistedPrimitiveMarks.nontrivialZero (d,t) s → s.re = (1:ℝ)/2) ↔
      DIRICHLET_GRH := by
  constructor
  · intro h q inst χ hp s h0 h1 hz
    let d : PrimitiveDirichletFactor := ⟨q, inst, χ, hp⟩
    have hs : InCriticalStrip s := ⟨h0, h1⟩
    apply h d 0 s
    refine ⟨hs, (WX01.twistedCompletion_zero_iff d 0 hs).mpr ?_⟩
    simpa [WX01.twistPoint, PrimitiveDirichletFactor.value, d] using hz
  · intro h d t s hs
    let _ : NeZero d.modulus := d.nonzero
    change InCriticalStrip s ∧ WX01.twistedCompletion d t s = 0 at hs
    have ht := WX01.twistPoint_strip t hs.1
    have hv := (WX01.twistedCompletion_zero_iff d t hs.1).mp hs.2
    have he := h d.modulus d.character d.primitive _ ht.1 ht.2 hv
    simpa [WX01.twistPoint] using he

/-- A check on the strength of the remaining budget. The converse
uses only the translate t = 0. No budget is supplied here. -/
theorem sparse_iff :
    (∀ (d : PrimitiveDirichletFactor) (t : ℝ), ∃ᶠ j in atTop,
      oddAnchor j * ((object d t).slope j - arithmetic (object d t).data.stat j) ≤ 1) ↔
      DIRICHLET_GRH := by
  rw [← all_marks_iff]
  exact forall_congr' fun d => forall_congr' fun t => (readout d t).iff_sparse.symm

end Primitive

/-- Choose one source for each index. A fallback is local to that
index, with no restriction on the remaining objects. -/
inductive GrandInput (Z : ℂ → Prop) where
  | characters (P : CharacterPresentation Z)
  | other (A : Completed Z) (growth : A.OrderBound)

def GrandInput.object {Z : ℂ → Prop} : GrandInput Z → Completed Z
  | .characters P => P.object
  | .other A _ => A

theorem GrandInput.order {Z : ℂ → Prop} (D : GrandInput Z) : D.object.OrderBound := by
  cases D with
  | characters P => exact P.order
  | other A h => exact h

variable (D : ∀ g, GrandInput (selectedFamilies.grand.nontrivialZero g))

def selected_model_h4_mixed :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (D g).object.slope
      (arithmetic (D g).object.data.stat) :=
  selected_model_h4_of_products (fun g => (D g).object) (fun g => (D g).order)

def selected_h4_mixed (hm : SelectedMatch (fun g => (D g).object)) :
    ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g)
      (bG g) (D g).object.slope (aG g) :=
  selected_h4_of_products (fun g => (D g).object) (fun g => (D g).order) hm

theorem selected_mixed_budget_iff (hm : SelectedMatch (fun g => (D g).object)) :
    (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * ((D g).object.slope j - aG g j) ≤ 1) ↔
      ∀ g, WX06.MeanTest (bG g) (D g).object.slope (aG g) :=
  selected_product_budget_iff (fun g => (D g).object) (fun g => (D g).order) hm

#print axioms Kernel.two_sided
#print axioms Kernel.envelope
#print axioms Kernel.hurwitzEven
#print axioms Kernel.hurwitzOdd
#print axioms Envelope.nonprincipal
#print axioms Envelope.twist
#print axioms Primitive.phase
#print axioms Primitive.twist_strip
#print axioms Primitive.object
#print axioms Primitive.order
#print axioms Primitive.readout
#print axioms characterReadout
#print axioms Completed.prod_multiplicity
#print axioms Completed.prod_atom
#print axioms Completed.prod_slope
#print axioms Completed.prod_arithmetic
#print axioms Completed.prod_match
#print axioms CharacterPresentation.of_product
#print axioms CharacterPresentation.of_primes
#print axioms CharacterPresentation.of_primes_squares
#print axioms CharacterPresentation.readout
#print axioms CharacterPresentation.sum_readout
#print axioms CharacterPresentation.sum_match
#print axioms Primitive.sparse_iff
#print axioms selected_model_h4_mixed
#print axioms selected_h4_mixed
#print axioms selected_mixed_budget_iff

end Secondgen.Admission.OddURH.GrandReadout

end
