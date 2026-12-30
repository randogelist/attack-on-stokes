import FrontierArchive.FiniteChecker.SearchAlgebra

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace CollatzReducedFrontier

open CollatzDaggerActual

/-- A symbolic affine state `A*j+B`. -/
structure AffState where
  slope : Nat
  bias : Nat
  deriving DecidableEq, Repr

/-- One ordinary-Collatz affine step, valid uniformly whenever the slope is even. -/
def AffState.step (x : AffState) : AffState :=
  if x.bias % 2 = 0 then
    ⟨x.slope / 2, x.bias / 2⟩
  else
    ⟨3 * x.slope, 3 * x.bias + 1⟩

/-- Compute a uniform affine prefix. `none` means the slope became odd, so the
    next parity depends on the free parameter and this cell must be refined. -/
def affineIter? : Nat → AffState → Option AffState
  | 0, x => some x
  | u + 1, x =>
      if x.slope % 2 = 0 then affineIter? u x.step else none

/-- Initial affine state of one reduced dyadic cell. -/
def sourceState (r d s : Nat) : AffState :=
  ⟨768 * 2^d, 768 * s + r⟩

/-- Uniform affine semantics of one symbolic ordinary-Collatz step. -/
theorem affStep_semantics {x : AffState}
    (hs : x.slope % 2 = 0) (j : Nat) :
    C (x.slope * j + x.bias) = x.step.slope * j + x.step.bias := by
  by_cases hb : x.bias % 2 = 0
  · have hA : x.slope = 2 * (x.slope / 2) := by omega
    have hB : x.bias = 2 * (x.bias / 2) := by omega
    have harg :
        x.slope * j + x.bias =
          (2 * (x.slope / 2)) * j + 2 * (x.bias / 2) := by
      exact congrArg₂ Nat.add (congrArg (fun a : Nat => a * j) hA) hB
    calc
      C (x.slope * j + x.bias) =
          C ((2 * (x.slope / 2)) * j + 2 * (x.bias / 2)) := congrArg C harg
      _ = (x.slope / 2) * j + (x.bias / 2) :=
        C_even_affine (x.slope / 2) (x.bias / 2) j
      _ = x.step.slope * j + x.step.bias := by
        simp [AffState.step, hb]
  · have hA : x.slope = 2 * (x.slope / 2) := by omega
    have hB : x.bias = 2 * (x.bias / 2) + 1 := by omega
    have harg :
        x.slope * j + x.bias =
          (2 * (x.slope / 2)) * j + (2 * (x.bias / 2) + 1) := by
      exact congrArg₂ Nat.add (congrArg (fun a : Nat => a * j) hA) hB
    have hSlope3 : 6 * (x.slope / 2) = 3 * x.slope := by omega
    have hBias3 : 6 * (x.bias / 2) + 4 = 3 * x.bias + 1 := by omega
    calc
      C (x.slope * j + x.bias) =
          C ((2 * (x.slope / 2)) * j + (2 * (x.bias / 2) + 1)) := congrArg C harg
      _ = (6 * (x.slope / 2)) * j + (6 * (x.bias / 2) + 4) :=
        C_odd_affine (x.slope / 2) (x.bias / 2) j
      _ = (3 * x.slope) * j + (3 * x.bias + 1) := by rw [hSlope3, hBias3]
      _ = x.step.slope * j + x.step.bias := by
        simp [AffState.step, hb]

/-- Soundness of the executable affine-prefix compiler. -/
theorem affineIter_sound :
    ∀ u x y, affineIter? u x = some y → ∀ j,
      iter u (x.slope * j + x.bias) = y.slope * j + y.bias := by
  intro u
  induction u with
  | zero =>
      intro x y h j
      simp [affineIter?] at h
      subst y
      rfl
  | succ u ih =>
      intro x y h j
      simp only [affineIter?] at h
      by_cases hs : x.slope % 2 = 0
      · simp only [hs, if_true] at h
        change iter u (C (x.slope * j + x.bias)) = y.slope * j + y.bias
        rw [affStep_semantics hs j]
        exact ih x.step y h j
      · simp only [hs, if_false] at h
        contradiction

/-- The compiler starts at exactly the reduced-cell affine form. -/
theorem sourceState_semantics (r d s j : Nat) :
    (sourceState r d s).slope * j + (sourceState r d s).bias =
      ReducedCell r d s j := by
  simp [sourceState, reducedCell_affine]

/-- Finite data for one cell.  No proof field and no universal quantifier is
    stored in the certificate. -/
inductive CellWitness
  | descent (u : Nat)
  | rail (u : Nat) (rail : QM28Rail) (a b : Nat)
  deriving DecidableEq, Repr

/-- Completely finite arithmetic validity test for one cell witness.
    The affine state is computed, not existentially supplied by the witness. -/
def CellWitness.Valid (r d s : Nat) : CellWitness → Prop
  | .descent u =>
      match affineIter? u (sourceState r d s) with
      | none => False
      | some y =>
          0 < u ∧ y.slope ≤ 768 * 2^d ∧ y.bias < 768 * s + r
  | .rail u qrail a b =>
      match affineIter? u (sourceState r d s) with
      | none => False
      | some y =>
          y.slope = qrail.slope * a ∧
          y.bias = qrail.slope * b + qrail.bias ∧
          28 * a ≤ 768 * 2^d ∧ 28 * b ≤ 768 * s + r

instance cellWitnessValidDecidable (r d s : Nat) (w : CellWitness) :
    Decidable (w.Valid r d s) := by
  cases w with
  | descent u =>
      cases h : affineIter? u (sourceState r d s) with
      | none => simp only [CellWitness.Valid, h]; infer_instance
      | some y => simp only [CellWitness.Valid, h]; infer_instance
  | rail u qrail a b =>
      cases h : affineIter? u (sourceState r d s) with
      | none => simp only [CellWitness.Valid, h]; infer_instance
      | some y => simp only [CellWitness.Valid, h]; infer_instance

/-- A valid finite cell datum implies the already-kernelized mixed-cell
    semantic closure. -/
theorem cellWitness_sound {r d s : Nat} {w : CellWitness}
    (hw : w.Valid r d s) : MixedCellClosed r d s := by
  cases w with
  | descent u =>
      simp only [CellWitness.Valid] at hw
      cases hy : affineIter? u (sourceState r d s) with
      | none =>
          simp [hy] at hw
      | some y =>
          rw [hy] at hw
          rcases hw with ⟨hu, hA, hB⟩
          left
          refine ⟨u, ?_⟩
          apply affine_descent_closes_cell (A := y.slope) (B := y.bias)
          · intro j
            have hsem := affineIter_sound u (sourceState r d s) y hy j
            rw [sourceState_semantics] at hsem
            exact hsem
          · exact hA
          · exact hB
  | rail u qrail a b =>
      simp only [CellWitness.Valid] at hw
      cases hy : affineIter? u (sourceState r d s) with
      | none =>
          simp [hy] at hw
      | some y =>
          rw [hy] at hw
          rcases hw with ⟨hA, hB, hSlope, hBias⟩
          right
          apply affine_rail_closes_cell (u := u) (a := a) (b := b) qrail
          · intro j
            have hsem := affineIter_sound u (sourceState r d s) y hy j
            rw [sourceState_semantics] at hsem
            rw [hsem, hA, hB]
            unfold QM28Rail.value
            ring
          · exact hSlope
          · exact hBias

/-- A depth-d certificate contains one tiny datum for every finite residue cell.
    Entries outside Reduced34 are ignored by the checker. -/
structure FiniteDepthWitness (d : Nat) where
  cell : Fin 768 → Fin (2^d) → CellWitness

/-- Finite proposition checked by kernel reduction. -/
def FiniteDepthWitness.Valid {d : Nat} (W : FiniteDepthWitness d) : Prop :=
  ∀ r : Fin 768, Reduced34Explicit r.1 →
    ∀ s : Fin (2^d), (W.cell r s).Valid r.1 d s.1

instance finiteDepthWitnessValidDecidable {d : Nat} (W : FiniteDepthWitness d) :
    Decidable W.Valid := by
  unfold FiniteDepthWitness.Valid
  infer_instance

/-- Executable finite checker. -/
def FiniteDepthWitness.check {d : Nat} (W : FiniteDepthWitness d) : Bool :=
  decide W.Valid

theorem FiniteDepthWitness.check_sound {d : Nat} (W : FiniteDepthWitness d)
    (h : W.check = true) : W.Valid := by
  exact of_decide_eq_true h

/-- Semantic finite-depth cover used only as a proof interface. -/
def FiniteDepthCover (d : Nat) : Prop :=
  ∀ r : Nat, r < 768 → Reduced34Explicit r →
    ∀ s : Nat, s < 2^d → MixedCellClosed r d s

/-- A checked finite witness supplies the semantic cover. -/
theorem checkedWitness_gives_cover {d : Nat} (W : FiniteDepthWitness d)
    (h : W.check = true) : FiniteDepthCover d := by
  have hv := W.check_sound h
  intro r hr hred s hs
  let rr : Fin 768 := ⟨r, hr⟩
  let ss : Fin (2^d) := ⟨s, hs⟩
  exact cellWitness_sound (hv rr hred ss)

/-- Reduced34 is periodic with period 768. -/
theorem reduced34_add_period (q r : Nat) :
    Reduced34 (768 * q + r) ↔ Reduced34 r := by
  have h384 : (768 * q + r) % 384 = r % 384 := by omega
  have h256 : (768 * q + r) % 256 = r % 256 := by omega
  simp only [Reduced34, Rooted384, CollatzResidualDyadic.Closed256, h384, h256]

/-- The global reduced carrier therefore gives one of the explicit 34 residues. -/
theorem reduced34_residue_explicit {m : Nat} (hm : Reduced34 m) :
    Reduced34Explicit (m % 768) := by
  have hr : m % 768 < 768 := Nat.mod_lt m (by omega)
  have hdecomp : m = 768 * (m / 768) + m % 768 := by
    omega
  have hres : Reduced34 (m % 768) := by
    rw [hdecomp] at hm
    exact (reduced34_add_period (m / 768) (m % 768)).mp hm
  let rfin : Fin 768 := ⟨m % 768, hr⟩
  exact (reduced34_explicit_period rfin).mp hres

/-- Every natural parameter decomposes into one depth-d dyadic cell. -/
theorem reducedCell_decompose (m d : Nat) :
    m = ReducedCell (m % 768) d ((m / 768) % 2^d)
      ((m / 768) / 2^d) := by
  unfold ReducedCell
  have h0 : m % 768 + 768 * (m / 768) = m := Nat.mod_add_div m 768
  have h1 : (m / 768) % 2^d + 2^d * ((m / 768) / 2^d) = m / 768 :=
    Nat.mod_add_div (m / 768) (2^d)
  omega

/-- A complete finite depth cover proves the reduced QM28 obligation. -/
theorem finiteDepthCover_implies_reducedLeastQM28
    {d : Nat} (hcover : FiniteDepthCover d) : ReducedLeastQM28 := by
  intro m hm hred
  let r := m % 768
  let s := (m / 768) % 2^d
  let j := (m / 768) / 2^d
  have hr : r < 768 := Nat.mod_lt m (by omega)
  have hs : s < 2^d := Nat.mod_lt (m / 768) (by positivity)
  have hre : Reduced34Explicit r := reduced34_residue_explicit hred
  have hclosed : MixedCellClosed r d s := hcover r hr hre s hs
  have hcell : m = ReducedCell r d s j := by
    simpa [r, s, j] using reducedCell_decompose m d
  exact global_minimum_mixed_cell_yields_QM28 hm hcell hclosed

/-- Main finite-certificate implication. -/
theorem CHECKED_FINITE_DEPTH_WITNESS_IMPLIES_COLLATZ
    (A : Rooted384Anchor) {d : Nat} (W : FiniteDepthWitness d)
    (hcheck : W.check = true) : CollatzDaggerActual.Collatz := by
  apply reducedLeastQM28_implies_collatz A
  exact finiteDepthCover_implies_reducedLeastQM28
    (checkedWitness_gives_cover W hcheck)

/-- Existential finite-witness form. -/
def AcceptedReducedFiniteWitness : Prop :=
  ∃ d : Nat, ∃ W : FiniteDepthWitness d, W.check = true

theorem ACCEPTED_REDUCED_FINITE_WITNESS_IMPLIES_COLLATZ
    (A : Rooted384Anchor) (h : AcceptedReducedFiniteWitness) :
    CollatzDaggerActual.Collatz := by
  rcases h with ⟨d, W, hW⟩
  exact CHECKED_FINITE_DEPTH_WITNESS_IMPLIES_COLLATZ A W hW

end CollatzReducedFrontier

#check CollatzReducedFrontier.AffState
#check CollatzReducedFrontier.affineIter_sound
#check CollatzReducedFrontier.CellWitness.Valid
#check CollatzReducedFrontier.cellWitness_sound
#check CollatzReducedFrontier.FiniteDepthWitness.check
#check CollatzReducedFrontier.FiniteDepthWitness.check_sound
#check CollatzReducedFrontier.CHECKED_FINITE_DEPTH_WITNESS_IMPLIES_COLLATZ
#check CollatzReducedFrontier.ACCEPTED_REDUCED_FINITE_WITNESS_IMPLIES_COLLATZ

#print axioms CollatzReducedFrontier.affineIter_sound
#print axioms CollatzReducedFrontier.cellWitness_sound
#print axioms CollatzReducedFrontier.FiniteDepthWitness.check_sound
#print axioms CollatzReducedFrontier.CHECKED_FINITE_DEPTH_WITNESS_IMPLIES_COLLATZ
