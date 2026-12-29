import ArithmeticExpNormal.Spine.Scalar
import ArithmeticExpNormal.Spine.Normal

/-! BX11. The hypotheses justify the algorithms and never supply digits. -/
namespace ArithmeticExpNormal
set_option autoImplicit false

/-- Uniform input to the rationality test. The dimension is positive
because the entry indices belong to Fin d. -/
def SpectralInputs : Prop :=
  ∀ {d : ℕ} (A : Series.ZMat d) (b : ℕ) (i j : Fin d), 0 < b →
    Spectral.Input A b i j (Series.target A b i j)

variable {d : ℕ}

/-- Only the proof of termination is required to run this function. -/
def matrixPrefix (A : Series.ZMat d) (b : ℕ) (i j : Fin d)
    (ht : Search.Stops (Search.matrixBoxes A b i j)) : ℕ → ℤ :=
  Search.read (Search.matrixBoxes A b i j) ht

/-- Ordinary bits for one matrix entry need spectral data only for that entry. -/
theorem matrix_correct (A : Series.ZMat d) (b : ℕ) (i j : Fin d) (hb : 0 < b)
    (hs : Spectral.Input A b i j (Series.target A b i j)) :
    ∃ ht : Search.Stops (Search.matrixBoxes A b i j),
      Binary.Correct (Series.target A b i j) (matrixPrefix A b i j ht) := by
  obtain ⟨hc, ht⟩ := Search.BX08 A b i j hb hs
  exact ⟨ht, Binary.BX01 (Search.read_spec hc ht)⟩

/-- The byte sequence already gives the canonical binary expansion. -/
theorem normal_prefix (s : ℤ) :
    Binary.Correct (Normal.value s) (Normal.«prefix» s) :=
  Binary.BX01 (Normal.BX09 s)

/-- The digit the shared decoder reads is exactly the bit from the byte sampler. -/
theorem bit_eq_emitted (s : ℤ) :
    Binary.bit (Normal.«prefix» s) = Normal.emitted s := by
  funext n
  unfold Binary.bit Normal.emitted
  rw [Normal.prefix_step]
  ring

/-- D01 and D02 with a common floor, update, accuracy and convergence contract.
The scalar shortcut has its own arithmetic supplier. -/
structure Statement : Prop where
  scalar : ∀ (a : ℤ) (b : ℕ) (hb : 0 < b),
    Binary.Correct (Real.exp ((a : ℝ) / b)) (Scalar.scalarPrefix a b hb)
  matrix : ∀ {m : ℕ} (A : Series.ZMat m) (b : ℕ) (i j : Fin m), 0 < b →
    ∃ ht : Search.Stops (Search.matrixBoxes A b i j),
      Binary.Correct (Series.target A b i j) (matrixPrefix A b i j ht)
  generated : ∀ s : ℤ,
    Binary.Correct (Normal.value s) (Normal.«prefix» s) ∧
    Binary.bit (Normal.«prefix» s) = Normal.emitted s ∧
    Normal.IsNormal (Normal.value s)

theorem BX11 (hs : SpectralInputs) (hn : Normal.Inputs) : Statement where
  scalar := Scalar.canonical
  matrix := by
    intro m A b i j hb
    exact matrix_correct A b i j hb (hs A b i j hb)
  generated := fun s => ⟨normal_prefix s, bit_eq_emitted s, Normal.BX10 hn s⟩

end ArithmeticExpNormal
