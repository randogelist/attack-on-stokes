import EmporerAllDimensions.Spine.Prefix

/-! The mixed range and topology remain proof targets. On the periodic face
the prefix supplies the torus representative, and uniqueness of unordered
sums identifies its lift among all functions with the same expansion. -/
set_option autoImplicit false
namespace EmporerAllDimensions
noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff

variable {a b d : ℕ}

abbrev Lift (a b : ℕ) := Residual (a + b) → Residual (a + b)

/-- Integrate one unit cell of the periodic coordinates and all noncompact axes. -/
def strip (a b : ℕ) : Set (Residual (a + b)) :=
  {x | ∀ j : Fin a, x (Fin.castAdd b j) ∈ Set.Ico (0 : ℝ) 1}

def PhysicalCore (a b : ℕ) (u : Lift a b) : Prop :=
  ContDiff ℝ ∞ u ∧
  (∀ (x : Residual (a + b)) (j : Fin a), u (x + Pi.single (Fin.castAdd b j) 1) = u x) ∧
  (∀ m : ℕ, MemLp (fun x => ‖iteratedFDeriv ℝ m u x‖) 2 (volume.restrict (strip a b))) ∧
  (∀ x, ∑ j : Fin (a + b), fderiv ℝ u x (Pi.single j 1) j = 0) ∧
  (b = 0 → ∀ i, ∫ x in strip a b, u x i = 0)

def integrand (a b : ℕ) (u : Lift a b) (i : Fin (a + b))
    (p : PairIndex a b) (x : Residual (a + b)) : ℂ :=
  (u x i : ℂ) * conj (BX01.wave (a := a) (b := b) p.1 p.2 x)

def analysis (a b : ℕ) (u : Lift a b) : Coeff a b :=
  fun i k n => ∫ x in strip a b, integrand a b u i (k, n) x

def Represents (a b : ℕ) (A : Coeff a b) (u : Lift a b) : Prop :=
  ∀ x i, HasSum (fun p : PairIndex a b =>
    A i p.1 p.2 * BX01.wave (a := a) (b := b) p.1 p.2 x) (u x i : ℂ)

/-- Mixed range and inverse. Integrability and the unordered sum are explicit
so totalized integrals and series cannot discharge the endpoint vacuously. -/
def MixedRange (a b : ℕ) : Prop :=
  (∀ u, PhysicalCore a b u →
    (∀ i p, IntegrableOn (integrand a b u i p) (strip a b)) ∧
    Admissible (analysis a b u) ∧ Represents a b (analysis a b u) u) ∧
  (∀ A : Coeff a b, Admissible A ↔
    ∃! u : Lift a b, PhysicalCore a b u ∧ analysis a b u = A)

/-- A separate topology clause compares physical L² jets with the moments of
array differences. Here all limits range over the indicated physical core. -/
def MixedTopology (a b : ℕ) : Prop :=
  ∀ {ι : Type} (l : Filter ι) (u : ι → Lift a b) (v : Lift a b),
    (∀ i, PhysicalCore a b (u i)) → PhysicalCore a b v →
    ((∀ m : ℕ, Filter.Tendsto (fun i =>
       ∫ x in strip a b, ‖iteratedFDeriv ℝ m (u i - v) x‖ ^ 2) l (nhds 0)) ↔
     (∀ m : ℕ, Filter.Tendsto (fun i =>
       ∑' p, levelTerm (analysis a b (u i) - analysis a b v) m p) l (nhds 0)))

/-- Representation part of the target. No declaration here asserts its proof. -/
def ANALYTICAL_EMPORER_ALL_DIMENSIONS : Prop :=
  ∀ a b : ℕ, 1 ≤ a + b → MixedRange a b ∧ MixedTopology a b

theorem representative_unique (A : Coeff a b) {u v : Lift a b}
    (hu : Represents a b A u) (hv : Represents a b A v) : u = v := by
  funext x i
  exact Complex.ofReal_injective ((hu x i).unique (hv x i))

theorem mixedRange_of_inverse
    (forward : ∀ u, PhysicalCore a b u →
      (∀ i p, IntegrableOn (integrand a b u i p) (strip a b)) ∧
      Admissible (analysis a b u) ∧ Represents a b (analysis a b u) u)
    (inverse : ∀ A : Coeff a b, Admissible A →
      ∃ u, PhysicalCore a b u ∧ analysis a b u = A) :
    MixedRange a b := by
  refine ⟨forward, fun A => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨u, hu, he⟩ := inverse A h
    refine ⟨u, ⟨hu, he⟩, ?_⟩
    rintro v ⟨hv, hvA⟩
    exact representative_unique A (hvA ▸ (forward v hv).2.2) (he ▸ (forward u hu).2.2)
  · rintro ⟨u, ⟨hu, he⟩, _⟩
    exact he ▸ (forward u hu).2.1

open AttackOnStokes.Bridges.D2_TORUS

/-- Literal specialization of the mixed wave to the prime-index periodic synthesis. -/
theorem periodic_reconstruction (P : Primes d) (c : constrainedSpace P)
    (x : Residual d) (i : Fin d) :
    HasSum (fun g : P.Index => c.val g i *
      BX01.wave (a := d) (b := 0) (P.valuation g) 0 x)
      ((((fourierLinearEquiv P).symm c).val (BX03.torusPoint x) i : ℝ) : ℂ) := by
  simpa only [BX01.wave_periodic, BX03.character] using BX03.synthesis_lift P c x i

/-- The periodic inverse has a unique pointwise representative even among
arbitrary functions. This does not identify the mixed physical core. -/
theorem periodic_representative (P : Primes d) (A : Coeff d 0) (h : Admissible A) :
    ∃! u : Lift d 0, Represents d 0 A u := by
  obtain ⟨u, ⟨_, hs⟩, _⟩ := (Prefix.periodic_range P A).mp h
  let v : Lift d 0 := fun x => u.val (BX03.torusPoint x)
  have hv : Represents d 0 A v := hs
  exact ⟨v, hv, fun _ hw => representative_unique A hw hv⟩

end
end EmporerAllDimensions
