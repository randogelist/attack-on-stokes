import BKQRH_OZI.RHRamanujan.OddZeta.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan.Atlas

private theorem atlas_not_congr {P Q : Prop} (h : P ↔ Q) :
    (¬ P ↔ ¬ Q) := by
  constructor
  · intro hn hq
    exact hn (h.mpr hq)
  · intro hn hp
    exact hn (h.mp hp)

private theorem atlas_not_and_iff (P Q : Prop) :
    (¬ (P ∧ Q)) ↔ (¬ P ∨ ¬ Q) := by
  classical
  constructor
  · intro h
    by_cases hp : P
    · exact Or.inr (fun hq => h ⟨hp, hq⟩)
    · exact Or.inl hp
  · intro h hpq
    rcases h with hp | hq
    · exact hp hpq.1
    · exact hq hpq.2

/-- The project Fourier OZI predicate and literal universal odd-zeta
irrationality agree relative to the canonical odd-residue data. -/
theorem ozi_iff_all_odd_irrational
    (D : CanonicalBKQROddData) :
    OZI ↔ AllOddIrrational := by
  calc
    OZI ↔ RAM_BKQR D.toCanonicalBKQRData :=
      (BKQ.RHRamanujan.ramanujan_iff_ozi
        D.toCanonicalBKQRData).symm
    _ ↔ AllOddIrrational :=
      BKQ.RHRamanujan.ramanujan_iff_all_odd D

/-- RH plus the canonical Ramanujan condition is equivalent to RH plus OZI. -/
theorem rh_and_ramanujan_iff_rh_and_ozi
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData) ↔
      (RHZeta ∧ OZI) := by
  constructor
  · rintro ⟨hRH, hRam⟩
    exact ⟨hRH, (BKQ.RHRamanujan.ramanujan_iff_ozi
      D.toCanonicalBKQRData).mp hRam⟩
  · rintro ⟨hRH, hOZI⟩
    exact ⟨hRH, (BKQ.RHRamanujan.ramanujan_iff_ozi
      D.toCanonicalBKQRData).mpr hOZI⟩

/-- RH plus the canonical Ramanujan condition is equivalent to RH plus the
literal odd-zeta assertion. -/
theorem rh_and_ramanujan_iff_rh_and_all_odd
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData) ↔
      (RHZeta ∧ AllOddIrrational) := by
  constructor
  · rintro ⟨hRH, hRam⟩
    exact ⟨hRH, (BKQ.RHRamanujan.ramanujan_iff_all_odd D).mp hRam⟩
  · rintro ⟨hRH, hOdd⟩
    exact ⟨hRH, (BKQ.RHRamanujan.ramanujan_iff_all_odd D).mpr hOdd⟩

/-- RH plus OZI is equivalent to RH plus literal universal odd-zeta
irrationality. -/
theorem rh_and_ozi_iff_rh_and_all_odd
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ OZI) ↔ (RHZeta ∧ AllOddIrrational) := by
  constructor
  · rintro ⟨hRH, hOZI⟩
    exact ⟨hRH, (ozi_iff_all_odd_irrational D).mp hOZI⟩
  · rintro ⟨hRH, hOdd⟩
    exact ⟨hRH, (ozi_iff_all_odd_irrational D).mpr hOdd⟩

/-- OZI form of the canonical BKQRH decomposition. -/
theorem bkqrh_iff_rh_and_ozi
    (D : CanonicalBKQROddData) :
    CX_BKQRH ↔ RHZeta ∧ OZI :=
  D.toCanonicalBKQRData.bkqrh_iff_rh_and_ozi

/-- A BKQRH witness simultaneously yields all four canonical components. -/
theorem bkqrh_implies_all_components
    (D : CanonicalBKQROddData) :
    CX_BKQRH →
      RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData ∧
        OZI ∧ AllOddIrrational := by
  intro h
  have hPair : RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData :=
    (BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData).mp h
  have hOZI : OZI :=
    (BKQ.RHRamanujan.ramanujan_iff_ozi
      D.toCanonicalBKQRData).mp hPair.2
  have hOdd : AllOddIrrational :=
    (BKQ.RHRamanujan.ramanujan_iff_all_odd D).mp hPair.2
  exact ⟨hPair.1, ⟨hPair.2, ⟨hOZI, hOdd⟩⟩⟩

/-- RH and rank-one BKQR Ramanujan reconstruct BKQRH. -/
theorem rh_and_ramanujan_implies_bkqrh
    (D : CanonicalBKQROddData) :
    RHZeta → RAM_BKQR D.toCanonicalBKQRData → CX_BKQRH := by
  intro hRH hRam
  exact (BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
    D.toCanonicalBKQRData).mpr ⟨hRH, hRam⟩

/-- RH and OZI reconstruct BKQRH. -/
theorem rh_and_ozi_implies_bkqrh
    (D : CanonicalBKQROddData) :
    RHZeta → OZI → CX_BKQRH := by
  intro hRH hOZI
  exact (bkqrh_iff_rh_and_ozi D).mpr ⟨hRH, hOZI⟩

/-- RH and literal universal odd-zeta irrationality reconstruct BKQRH. -/
theorem rh_and_all_odd_implies_bkqrh
    (D : CanonicalBKQROddData) :
    RHZeta → AllOddIrrational → CX_BKQRH := by
  intro hRH hOdd
  exact (BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D).mpr
    ⟨hRH, hOdd⟩

/-- On the RH fiber, BKQRH is exactly rank-one BKQR Ramanujan. -/
theorem bkqrh_iff_ramanujan_on_rh
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    CX_BKQRH ↔ RAM_BKQR D.toCanonicalBKQRData := by
  constructor
  · intro h
    exact ((BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData).mp h).2
  · intro hRam
    exact (BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData).mpr ⟨hRH, hRam⟩

/-- On the RH fiber, BKQRH is exactly OZI. -/
theorem bkqrh_iff_ozi_on_rh
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    CX_BKQRH ↔ OZI := by
  constructor
  · intro h
    exact ((bkqrh_iff_rh_and_ozi D).mp h).2
  · intro hOZI
    exact (bkqrh_iff_rh_and_ozi D).mpr ⟨hRH, hOZI⟩

/-- On the RH fiber, BKQRH is exactly literal universal odd-zeta
irrationality. -/
theorem bkqrh_iff_all_odd_on_rh
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    CX_BKQRH ↔ AllOddIrrational := by
  constructor
  · intro h
    exact ((BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D).mp h).2
  · intro hOdd
    exact (BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D).mpr
      ⟨hRH, hOdd⟩

/-- On the Ramanujan fiber, BKQRH is exactly RH. -/
theorem bkqrh_iff_rh_on_ramanujan
    (D : CanonicalBKQROddData)
    (hRam : RAM_BKQR D.toCanonicalBKQRData) :
    CX_BKQRH ↔ RHZeta := by
  constructor
  · intro h
    exact ((BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData).mp h).1
  · intro hRH
    exact (BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData).mpr ⟨hRH, hRam⟩

/-- On the OZI fiber, BKQRH is exactly RH. -/
theorem bkqrh_iff_rh_on_ozi
    (D : CanonicalBKQROddData) (hOZI : OZI) :
    CX_BKQRH ↔ RHZeta := by
  constructor
  · intro h
    exact ((bkqrh_iff_rh_and_ozi D).mp h).1
  · intro hRH
    exact (bkqrh_iff_rh_and_ozi D).mpr ⟨hRH, hOZI⟩

/-- On the literal all-odd fiber, BKQRH is exactly RH. -/
theorem bkqrh_iff_rh_on_all_odd
    (D : CanonicalBKQROddData) (hOdd : AllOddIrrational) :
    CX_BKQRH ↔ RHZeta := by
  constructor
  · intro h
    exact ((BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D).mp h).1
  · intro hRH
    exact (BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D).mpr
      ⟨hRH, hOdd⟩

/-- Failure of BKQRH decomposes into failure of RH or failure of Ramanujan. -/
theorem not_bkqrh_iff_not_rh_or_not_ramanujan
    (D : CanonicalBKQROddData) :
    (¬ CX_BKQRH) ↔
      (¬ RHZeta) ∨ (¬ RAM_BKQR D.toCanonicalBKQRData) := by
  calc
    (¬ CX_BKQRH) ↔
        ¬ (RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData) :=
      atlas_not_congr
        (BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
          D.toCanonicalBKQRData)
    _ ↔ (¬ RHZeta) ∨ (¬ RAM_BKQR D.toCanonicalBKQRData) :=
      atlas_not_and_iff RHZeta (RAM_BKQR D.toCanonicalBKQRData)

/-- Failure of BKQRH decomposes into failure of RH or failure of OZI. -/
theorem not_bkqrh_iff_not_rh_or_not_ozi
    (D : CanonicalBKQROddData) :
    (¬ CX_BKQRH) ↔ (¬ RHZeta) ∨ (¬ OZI) := by
  calc
    (¬ CX_BKQRH) ↔ ¬ (RHZeta ∧ OZI) :=
      atlas_not_congr (bkqrh_iff_rh_and_ozi D)
    _ ↔ (¬ RHZeta) ∨ (¬ OZI) :=
      atlas_not_and_iff RHZeta OZI

/-- Failure of BKQRH decomposes into failure of RH or failure of literal
universal odd-zeta irrationality. -/
theorem not_bkqrh_iff_not_rh_or_not_all_odd
    (D : CanonicalBKQROddData) :
    (¬ CX_BKQRH) ↔ (¬ RHZeta) ∨ (¬ AllOddIrrational) := by
  calc
    (¬ CX_BKQRH) ↔ ¬ (RHZeta ∧ AllOddIrrational) :=
      atlas_not_congr
        (BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D)
    _ ↔ (¬ RHZeta) ∨ (¬ AllOddIrrational) :=
      atlas_not_and_iff RHZeta AllOddIrrational

/-- On the RH fiber, failure of BKQRH is exactly failure of Ramanujan. -/
theorem not_bkqrh_iff_not_ramanujan_on_rh
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    (¬ CX_BKQRH) ↔ (¬ RAM_BKQR D.toCanonicalBKQRData) :=
  atlas_not_congr (bkqrh_iff_ramanujan_on_rh D hRH)

/-- On the RH fiber, failure of BKQRH is exactly failure of OZI. -/
theorem not_bkqrh_iff_not_ozi_on_rh
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    (¬ CX_BKQRH) ↔ (¬ OZI) :=
  atlas_not_congr (bkqrh_iff_ozi_on_rh D hRH)

/-- On the RH fiber, failure of BKQRH is exactly failure of literal universal
odd-zeta irrationality. -/
theorem not_bkqrh_iff_not_all_odd_on_rh
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    (¬ CX_BKQRH) ↔ (¬ AllOddIrrational) :=
  atlas_not_congr (bkqrh_iff_all_odd_on_rh D hRH)

/-- Reusable six-node equivalence package. -/
structure CanonicalBKQREquivalenceAtlas
    (D : CanonicalBKQROddData) : Prop where
  ramanujan_iff_ozi :
    RAM_BKQR D.toCanonicalBKQRData ↔ OZI
  ramanujan_iff_allOdd :
    RAM_BKQR D.toCanonicalBKQRData ↔ AllOddIrrational
  ozi_iff_allOdd :
    OZI ↔ AllOddIrrational
  bkqrh_iff_rh_ramanujan :
    CX_BKQRH ↔ RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData
  bkqrh_iff_rh_ozi :
    CX_BKQRH ↔ RHZeta ∧ OZI
  bkqrh_iff_rh_allOdd :
    CX_BKQRH ↔ RHZeta ∧ AllOddIrrational

/-- The canonical data inhabit the complete six-node equivalence package. -/
theorem canonical_bkqr_equivalence_atlas
    (D : CanonicalBKQROddData) :
    CanonicalBKQREquivalenceAtlas D where
  ramanujan_iff_ozi :=
    BKQ.RHRamanujan.ramanujan_iff_ozi D.toCanonicalBKQRData
  ramanujan_iff_allOdd :=
    BKQ.RHRamanujan.ramanujan_iff_all_odd D
  ozi_iff_allOdd := ozi_iff_all_odd_irrational D
  bkqrh_iff_rh_ramanujan :=
    BKQ.RHRamanujan.bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData
  bkqrh_iff_rh_ozi := bkqrh_iff_rh_and_ozi D
  bkqrh_iff_rh_allOdd :=
    BKQ.RHRamanujan.bkqrh_iff_rh_and_all_odd_irrational D

/-- Reusable equivalence package specialized to an assumed RH fiber. -/
structure BKQRRHFiberAtlas (D : CanonicalBKQROddData) : Prop where
  rh : RHZeta
  bkqrh_iff_ramanujan :
    CX_BKQRH ↔ RAM_BKQR D.toCanonicalBKQRData
  bkqrh_iff_ozi :
    CX_BKQRH ↔ OZI
  bkqrh_iff_allOdd :
    CX_BKQRH ↔ AllOddIrrational
  ramanujan_iff_ozi :
    RAM_BKQR D.toCanonicalBKQRData ↔ OZI
  ramanujan_iff_allOdd :
    RAM_BKQR D.toCanonicalBKQRData ↔ AllOddIrrational
  ozi_iff_allOdd :
    OZI ↔ AllOddIrrational

/-- Under RH all four arithmetic nodes form one equivalence class. -/
theorem rh_fiber_equivalence_atlas
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    BKQRRHFiberAtlas D where
  rh := hRH
  bkqrh_iff_ramanujan := bkqrh_iff_ramanujan_on_rh D hRH
  bkqrh_iff_ozi := bkqrh_iff_ozi_on_rh D hRH
  bkqrh_iff_allOdd := bkqrh_iff_all_odd_on_rh D hRH
  ramanujan_iff_ozi :=
    BKQ.RHRamanujan.ramanujan_iff_ozi D.toCanonicalBKQRData
  ramanujan_iff_allOdd :=
    BKQ.RHRamanujan.ramanujan_iff_all_odd D
  ozi_iff_allOdd := ozi_iff_all_odd_irrational D

end BKQ.RHRamanujan.Atlas
