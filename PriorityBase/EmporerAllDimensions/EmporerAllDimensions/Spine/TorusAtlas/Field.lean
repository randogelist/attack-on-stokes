import EmporerAllDimensions.Spine.TorusTwo

/-!
Finite Fourier data for the Emporer T² atlas. The eight signed pairs are
specified directly on the lattice, independently of any slot numbering.
The coefficient theorem concerns the exact field before display scaling,
table interpolation and fractal iteration.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

open AttackOnStokes.Bridges.D2_TORUS
open ModifiedNSE SchwartzSplit
open scoped BigOperators

abbrev Counts := Fin 16 → ℝ
abbrev Modes := Fin 8 → ℂ

/-- Subtract the mean on the original window and only then extend by zero. -/
def centered (c : Counts) (n : ℕ) : ℝ :=
  if h : n < 16 then c ⟨n,h⟩ - (∑ i, c i) / 16 else 0

def pairSlots (a : ℕ → ℝ) (j : Fin 8) : ℂ :=
  RealSlots.joinReal (a j.val) (a (j.val + 8))

def baseModes (c : Counts) : Modes := pairSlots (centered c)

def freq (j : Fin 8) : Frequency 2 :=
  let v : ℤ × ℤ := match j.val with
    | 0 => (1, 1)
    | 1 => (0, 1)
    | 2 => (1, 0)
    | 3 => (1, -1)
    | 4 => (2, 1)
    | 5 => (1, 2)
    | 6 => (2, -1)
    | _ => (1, -2)
  fun i => if i = 0 then v.1 else v.2

/-- The selected free coordinate of (q,-p) times this factor is one. -/
def scale (j : Fin 8) : ℝ :=
  let k := freq j
  if (k 1).natAbs ≤ (k 0).natAbs then -1 / (k 0 : ℝ) else 1 / (k 1 : ℝ)

def positivePart (z : Modes) (k : Frequency 2) : ℂ :=
  ∑ j : Fin 8, if k = freq j then (scale j : ℂ) * z j else 0

/-- The perpendicular vector is odd, so its multiplier must be anti-Hermitian. -/
def amplitude (z : Modes) (k : Frequency 2) : ℂ :=
  positivePart z k - star (positivePart z (-k))

def normal (k : Frequency 2) (i : Fin 2) : ℂ :=
  if i = 0 then (k 1 : ℂ) else -(k 0 : ℂ)

def spectrum (z : Modes) : Coefficients 2 :=
  fun k i => normal k i * amplitude z k

def supportWindow : Finset (Frequency 2) :=
  Finset.univ.image freq ∪ Finset.univ.image (fun j => -freq j)

private theorem vanishes (z : Modes) (k : Frequency 2) (h : ∀ j, k ≠ freq j) :
    positivePart z k = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact if_neg (h j)

theorem outside (z : Modes) (k : Frequency 2) (h : k ∉ supportWindow) (i : Fin 2) :
    spectrum z k i = 0 := by
  have hp : ∀ j, k ≠ freq j := by
    intro j e
    exact h (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩)))
  have hn : ∀ j, -k ≠ freq j := by
    intro j e
    have he : -freq j = k := by rw [← e, neg_neg]
    exact h (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, he⟩)))
  simp [spectrum, amplitude, vanishes z k hp, vanishes z (-k) hn]

/-- Every weighted moment exists. The mean is zero, the field is real,
and its two Fourier components are perpendicular to the frequency. -/
theorem constrained (z : Modes) : Primes.Constraint (spectrum z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m i
    apply summable_of_ne_finset_zero (s := supportWindow)
    intro k hk
    simp [outside z k hk i]
  · intro i
    simp [spectrum, normal]
  · intro k i
    by_cases hi : i = 0 <;>
      simp [spectrum, normal, hi, amplitude, Complex.star_def] <;> ring
  · intro k
    rw [Fin.sum_univ_two]
    simp [spectrum, normal] <;> ring

def field (z : Modes) : physicalSpace 2 :=
  ⟨PhysicalFourierSynthesis.field (spectrum z), reconstructed_admissible (constrained z)⟩

/-- A concrete Euclidean source in any dimension d ≥ 2. -/
def liftField (d : ℕ) (hd : 2 ≤ d) (z : Modes) : Fields d :=
  fromTorus d hd (field z)

/-- The normalized Fourier readout recovers all coefficients. The specified
source and a distinct second source have the very same torus image. -/
def Realized (d : ℕ) (hd : 2 ≤ d) (z : Modes) : Prop :=
  Primes.Constraint (spectrum z) ∧
  Physical.coeff (field z).val = spectrum z ∧
  toTorus d hd (liftField d hd z) = field z ∧
  ∃ w : Fields d, w ≠ liftField d hd z ∧ toTorus d hd w = field z

theorem realize (d : ℕ) (hd : 2 ≤ d) (z : Modes) : Realized d hd z := by
  have h : toTorus d hd (liftField d hd z) = field z := to_from d hd (field z)
  refine ⟨constrained z, reconstructed_coeff (constrained z), h, ?_⟩
  obtain ⟨u, hu, hz⟩ := nonzero_kernel d hd
  refine ⟨liftField d hd z + u, ?_, ?_⟩
  · intro he
    exact hu (add_left_cancel (he.trans (add_zero _).symm))
  · rw [map_add, hz, add_zero, h]

end EmporerAllDimensions.TorusTwo.Atlas
end
