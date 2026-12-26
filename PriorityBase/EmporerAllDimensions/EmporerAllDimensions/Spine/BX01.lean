import EmporerAllDimensions.Spine.Core
import Spine.Bridges.D2_TORUS
import Mathlib.Algebra.Order.Floor.Ring

/-! The two blocks of valuations, the exact half-open cells and the cardinal
sinc factor. The frequency equivalence below is set-theoretic. Transport of
the measure and Plancherel across these cells is a separate step. -/
set_option autoImplicit false
namespace EmporerAllDimensions.BX01
noncomputable section

open AttackOnStokes.Bridges.D2_TORUS
open MeasureTheory
open scoped BigOperators

variable {a b d : ℕ}

def join (d b : ℕ) : (Lattice d × Lattice b) ≃ Lattice (d + b) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun j => v (Fin.castAdd b j), fun j => v (Fin.natAdd d j))
  left_inv p := by
    apply Prod.ext
    · funext i
      exact Fin.append_left p.1 p.2 i
    · funext j
      exact Fin.append_right p.1 p.2 j
  right_inv v := by
    refine funext (Fin.addCases (fun i => ?_) (fun j => ?_))
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j

/-- p-primes label the integer cell and q-primes label the Fourier index inside it. -/
def address (P : Primes (a + b + b)) : PairIndex a b ≃ P.Index :=
  (join (a + b) b).trans P.index

theorem read_address (P : Primes (a + b + b)) (k : Lattice (a + b)) (n : Lattice b) :
    P.valuation (address (a := a) (b := b) P (k,n)) = Fin.append k n :=
  P.valuation_index (Fin.append k n)

theorem address_add (P : Primes (a + b + b)) (x y : PairIndex a b) :
    address (a := a) (b := b) P (x + y) =
      address (a := a) (b := b) P x * address (a := a) (b := b) P y := by
  change P.index (Fin.append (x.1 + y.1) (x.2 + y.2)) =
    P.index (Fin.append x.1 x.2) * P.index (Fin.append y.1 y.2)
  rw [← P.index_add]
  apply congrArg P.index
  refine funext (Fin.addCases (fun i => ?_) (fun j => ?_))
  · simp only [Pi.add_apply, Fin.append_left]
  · simp only [Pi.add_apply, Fin.append_right]

def centre (x : Residual b) : Lattice b := fun j => ⌊x j + 1 / 2⌋
def remainder (x : Residual b) : Residual b := fun j => x j - (centre x j : ℝ)

theorem remainder_mem (x : Residual b) : remainder x ∈ cube b := by
  intro j
  have h := Int.floor_le (x j + 1 / 2)
  have h' := Int.lt_floor_add_one (x j + 1 / 2)
  unfold remainder centre
  constructor <;> linarith

def assemble (k : Lattice b) (t : Residual b) : Residual b :=
  fun j => (k j : ℝ) + t j

theorem centre_assemble (k : Lattice b) (t : Residual b) (ht : t ∈ cube b) :
    centre (assemble k t) = k := by
  funext j
  obtain ⟨hl, hr⟩ := ht j
  unfold centre assemble
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Cell boundaries have a unique owner, including at the negative half-integers. -/
def euclideanCells (b : ℕ) : Residual b ≃ (Lattice b × ↥(cube b)) where
  toFun x := (centre x, ⟨remainder x, remainder_mem x⟩)
  invFun p := assemble p.1 p.2.val
  left_inv x := by
    funext j
    change (centre x j : ℝ) + (x j - (centre x j : ℝ)) = x j
    ring
  right_inv := by
    rintro ⟨k, t, ht⟩
    apply Prod.ext
    · exact centre_assemble k t ht
    · apply Subtype.ext
      change remainder (assemble k t) = t
      funext j
      unfold remainder
      rw [centre_assemble k t ht]
      simp [assemble]

/-- The periodic factor remains discrete. -/
def cells (a b : ℕ) :
    (Lattice a × Residual b) ≃ (Lattice (a + b) × ↥(cube b)) :=
  ((Equiv.prodCongr (Equiv.refl (Lattice a)) (euclideanCells b)).trans
    (Equiv.prodAssoc (Lattice a) (Lattice b) ↥(cube b)).symm).trans
    (Equiv.prodCongr (join a b) (Equiv.refl ↥(cube b)))

def cardinalSinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (t * Real.pi) / (t * Real.pi)

def packet (n : Lattice b) (y : Residual b) : ℝ :=
  ∏ j, cardinalSinc (y j - (n j : ℝ))

theorem cardinal_integer (z : ℤ) :
    cardinalSinc (z : ℝ) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · simp [cardinalSinc, hz]
  · simp [cardinalSinc, hz, Real.sin_int_mul_pi]

theorem packet_sample (n r : Lattice b) :
    packet n (fun j => (r j : ℝ)) = if r = n then 1 else 0 := by
  classical
  by_cases hr : r = n
  · subst r
    simp [packet, cardinalSinc]
  · rw [if_neg hr]
    obtain ⟨j, hj⟩ : ∃ j, r j ≠ n j := by
      by_contra! h
      exact hr (funext h)
    unfold packet
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [← Int.cast_sub, cardinal_integer, if_neg (sub_ne_zero.mpr hj)]

/-- Cell analysis in the cycle-frequency normalization of (2). -/
def cellAnalysis (B : Residual b → ℂ) (n : Lattice b) : ℂ :=
  ∫ t in cube b, B t * Complex.exp
    ((∑ j, (n j : ℂ) * (t j : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I))

def wave (k : Lattice (a + b)) (n : Lattice b) (x : Residual (a + b)) : ℂ :=
  Complex.exp (∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (x j : ℂ)) *
    (packet n (fun j => x (Fin.natAdd a j)) : ℂ)

theorem wave_periodic (k : Lattice a) (x : Residual a) (n : Lattice 0) :
    wave (a := a) (b := 0) k n x =
      Complex.exp (∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (x j : ℂ)) := by
  simp [wave, packet]

end
end EmporerAllDimensions.BX01
