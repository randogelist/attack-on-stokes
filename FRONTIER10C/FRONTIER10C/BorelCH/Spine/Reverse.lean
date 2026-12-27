import FRONTIER10C.BorelCH.Spine.Forward

namespace FRONTIER10C.BorelCH

set_option autoImplicit false

variable {I J : Type} [TopologicalSpace I] [DiscreteTopology I]

/-- Every first-letter test has open fibers, even for an arbitrary color type. -/
private theorem firstDigit_borel (f : I → J) (j : J) :
    @MeasurableSet (W I) (borel (W I)) {x | f (x 0) = j} := by
  have h₀ : Continuous (fun x : W I => x 0) :=
    continuous_apply (A := fun _ : ℕ => I) 0
  have hopen : IsOpen {x : W I | f (x 0) = j} :=
    (isOpen_discrete {a : I | f a = j}).preimage h₀
  change MeasurableSpace.GenerateMeasurable {U : Set (W I) | IsOpen U}
    {x : W I | f (x 0) = j}
  exact MeasurableSpace.GenerateMeasurable.basic _ hopen

/-- An injective first-letter test rules out every monochromatic isometry. -/
private theorem firstDigit_noCopy (f : I ↪ J) {a b : I} (hab : a ≠ b) :
    ¬ CoverCopy (fun j : J => {x : W I | f (x 0) = j}) := by
  letI : MetricSpace (W I) := PiNat.metricSpace (E := fun _ : ℕ => I)
  intro hcopy
  change ∃ (e : W I → W I) (j : J), Isometry e ∧ ∀ x, f (e x 0) = j at hcopy
  obtain ⟨e, j, he, hmono⟩ := hcopy
  let x : W I := fun _ => a
  let y : W I := fun _ => b
  have hprefix : e x ∈ PiNat.cylinder (e y) 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst i
    exact f.injective ((hmono x).trans (hmono y).symm)
  have hsource : x ∈ PiNat.cylinder y 1 := by
    apply PiNat.mem_cylinder_iff_dist_le.mpr
    exact (he.dist_eq x y).symm.le.trans
      (PiNat.mem_cylinder_iff_dist_le.mp hprefix)
  exact hab (hsource 0 Nat.zero_lt_one)

theorem colors_lt [Nontrivial I] (h : ColorPrinciple I J) :
    Cardinal.mk J < Cardinal.mk I := by
  apply lt_of_not_ge
  intro hle
  obtain ⟨f⟩ := (Cardinal.le_def I J).mp hle
  obtain ⟨a, b, hab⟩ := exists_pair_ne I
  exact firstDigit_noCopy f hab (h (fun x => f (x 0)) (firstDigit_borel f))

/-- The sharp threshold for a fixed discrete alphabet of cardinality ℵ₂. -/
theorem colorPrinciple_iff (hI : Cardinal.mk I = Cardinal.aleph 2) :
    ColorPrinciple I J ↔ Cardinal.mk J ≤ Cardinal.aleph 1 := by
  constructor
  · intro h
    letI : Nontrivial I := Cardinal.one_lt_iff_nontrivial.mp (by
      rw [hI]
      exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph 2))
    have hlt := colors_lt h
    rw [hI, ← one_add_one_eq_two, ← Cardinal.succ_aleph, Order.lt_succ_iff] at hlt
    exact hlt
  · exact fun hJ => colors_of_cover (cover_of_small hI hJ)

theorem coverPrinciple_iff (hI : Cardinal.mk I = Cardinal.aleph 2) :
    CoverPrinciple I J ↔ Cardinal.mk J ≤ Cardinal.aleph 1 :=
  ⟨fun h => (colorPrinciple_iff hI).mp (colors_of_cover h), cover_of_small hI⟩

end FRONTIER10C.BorelCH
