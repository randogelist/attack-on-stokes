import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHResidualMass

/-!
# Reduction for the fixed marked-zero predicate

The compact theorem discharges literal character zeros directly.
For a remaining zero, one representative on the right suffices.
The analytic tests are applied after removing any signed Dirichlet product.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter

def CharacterZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ ∃ (q : ℕ) (hq : NeZero q),
    letI : NeZero q := hq
    ∃ χ : DirichletCharacter ℂ q,
    χ.IsPrimitive ∧ χ.LFunction s = 0

theorem character_line {s : ℂ} (h : CharacterZero s) : s.re = (1:ℝ)/2 := by
  obtain ⟨hl,hu,q,inst,χ,hp,hz⟩ := h
  let _ : NeZero q := inst
  exact literal_primitive q χ hp s hl hu hz

/-- Only equality of the unions of marked zeros is needed. The object
types, including repeated tags for the same sector, need not coincide. -/
theorem universal_iff_remaining {ι : Type} (marked : ι → ℂ → Prop)
    (remaining : ℂ → Prop)
    (split : ∀ s, (∃ i, marked i s) ↔ CharacterZero s ∨ remaining s) :
    (∀ i s, marked i s → s.re = (1:ℝ)/2) ↔
      (∀ s, remaining s → s.re = (1:ℝ)/2) := by
  constructor
  · intro h s hs
    obtain ⟨i,hi⟩ := (split s).mpr (Or.inr hs)
    exact h i s hi
  · intro h i s hs
    exact ((split s).mp ⟨i,hs⟩).elim character_line (h s)

def AfterRemoval (F : ℂ → ℂ) : Prop :=
  ∃ D : ℂ → ℂ, DirichletPart D ∧
    ((∃ᶠ j : ℕ in atTop, F (3+2*(j:ℂ)) = D (3+2*(j:ℂ))) ∨
     (∃ g : ℕ → ℂ,
       (∃ᶠ j : ℕ in atTop, D (3+2*(j:ℂ)) / F (3+2*(j:ℂ)) = LSeries g (3+2*(j:ℂ))) ∧
       FrequentTest (MassTest g)) ∨
     (∃ G : ℂ → ℂ, HasInverseSeries G ∧ Matches F D G ∧
       FrequentTest (UniformTest (delta (samples G)))))

theorem AfterRemoval.right {F : ℂ → ℂ} (h : AfterRemoval F) (hf : RegularRight F)
    {s : ℂ} (hs : 1/2 < s.re) (hn : s ≠ 1) : F s ≠ 0 := by
  obtain ⟨D,hd,he | ⟨g,he,hm⟩ | ⟨G,hg,he,ht⟩⟩ := h
  · exact right_of_sparse_dirichlet hf hd he hs hn
  · exact right_of_residual_mass hf hd he hm hs hn
  · exact right_of_residual_panels hf hd hg he ht hs hn

theorem DirichletPart.afterRemoval {D : ℂ → ℂ} (h : DirichletPart D) :
    AfterRemoval D :=
  ⟨D,h,Or.inl (Eventually.of_forall fun _ => rfl).frequently⟩

theorem DirichletPart.rightData {D : ℂ → ℂ} (h : DirichletPart D) : RegularRight D :=
  ⟨h.series.1,fun _ hs => h.nonzero hs,fun _ hs hn => (h.regular hs hn).2⟩

/-- Only one of the zero and its reflection needs an analytic representative.
Its imaginary part and its object label may change. -/
def RightWitness (s : ℂ) : Prop :=
  ∃ (F : ℂ → ℂ) (t : ℂ), RegularRight F ∧ AfterRemoval F ∧ t ≠ 1 ∧ F t = 0 ∧
    t.re = 1/2 + |s.re - 1/2|

theorem rightWitness_line {s : ℂ} (h : RightWitness s) : s.re = (1:ℝ)/2 := by
  obtain ⟨F,t,hf,hr,hn,hz,he⟩ := h
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  exact hr.right hf (by linarith : 1/2 < t.re) hn hz

theorem universal_of_dirichlet_and_residual {ι : Type} (marked : ι → ℂ → Prop)
    (remaining : ℂ → Prop)
    (split : ∀ s, (∃ i, marked i s) ↔ CharacterZero s ∨ remaining s)
    (cover : ∀ s, remaining s → RightWitness s) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 :=
  (universal_iff_remaining marked remaining split).mpr fun s hs =>
    rightWitness_line (cover s hs)

/-- For each pair, exact sparse data alone suffice when both sides agree
with signed products of character L-functions. -/
theorem universal_of_sparse_products {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ) (hf : ∀ a, RegularRight (F a))
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (matchOdd : ∀ a, ∃ D : ℂ → ℂ, DirichletPart D ∧
      ∃ᶠ j : ℕ in atTop, F a (3+2*(j:ℂ)) = D (3+2*(j:ℂ))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 := by
  have hu (a : A) (z : ℂ) (hn : z ≠ 1) (hz : F a z = 0) : z.re ≤ 1/2 := by
    obtain ⟨D,hd,he⟩ := matchOdd a
    exact le_of_not_gt fun h => right_of_sparse_dirichlet (hf a) hd he h hn hz
  intro i s hs
  obtain ⟨a,b,t,hs1,ht1,ha,hb,he⟩ := cover i s hs
  linarith only [hu a s hs1 ha, hu b t ht1 hb, he]

#print axioms New.grh
#print axioms literal_primitive
#print axioms DirichletPart.regular
#print axioms inverse_eq_of_frequent
#print axioms matches_exact
#print axioms right_of_sparse_dirichlet
#print axioms right_of_residual_mass
#print axioms right_of_residual_panels
#print axioms character_line
#print axioms universal_iff_remaining
#print axioms AfterRemoval.right
#print axioms universal_of_dirichlet_and_residual
#print axioms universal_of_sparse_products

end Secondgen.Admission.OddURH

end
