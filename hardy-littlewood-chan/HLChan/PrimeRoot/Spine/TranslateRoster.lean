import HLChan.PrimeRoot.Spine.Sparse

/-!
Coverage and injectivity for the full translation blocks in §65.2.
Each copy recovers its offset from its least positive shift. The last
block may exceed U, but all copies are still admissible at width 2U.
-/

open MasterPackage.HardyLittlewood.Composite194

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

def family (k U : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 U).powersetCard k).filter
    (fun D => ∀ p ∈ smallPrimes k, occupied D p < p)

def copies (k t U : ℕ) : Finset (Finset ℕ × ℕ) :=
  (roster k t U) ×ˢ Finset.range (min t U)

def emit (w : Finset ℕ × ℕ) : Finset ℕ := Composite194.shift w.2 w.1

/-- Translation permutes the occupied residue classes for every positive modulus. -/
theorem occupied_shift (x : ℕ) (D : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    occupied (shift x D) p = occupied D p := by
  unfold occupied
  symm
  have bound {r : ℕ} (hr : r ∈ D.image (fun d => d % p)) : r < p := by
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr
    exact Nat.mod_lt _ hp
  refine Finset.card_bij (fun r _ => (x + r) % p) ?_ ?_ ?_
  · intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_image.mpr
      ⟨x + d, Finset.mem_image.mpr ⟨d, hd, rfl⟩, (Nat.add_mod_mod x d p).symm⟩
  · intro r hr s hs he
    have hc := Nat.ModEq.add_left_cancel' x (show Nat.ModEq p (x + r) (x + s) from he)
    change r % p = s % p at hc
    rwa [Nat.mod_eq_of_lt (bound hr), Nat.mod_eq_of_lt (bound hs)] at hc
  · intro r hr
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨d % p, Finset.mem_image.mpr ⟨d, hd, rfl⟩, Nat.add_mod_mod x d p⟩

/-- Subtract the remainder of the minimum minus one. -/
theorem family_cover {k t U : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t) (hu : 1 ≤ U) :
    family k U ⊆ (copies k t U).image emit := by
  intro D hD
  obtain ⟨hp, had⟩ := Finset.mem_filter.mp hD
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  let a := D.min' hne
  have ha : a ∈ D := Finset.min'_mem D hne
  have hap := (Finset.mem_Icc.mp (hsub ha)).1
  have hmin (d : ℕ) (hd : d ∈ D) : a ≤ d := Finset.min'_le D d hd
  let h := min t U
  have hh : 0 < h := lt_min_iff.mpr ⟨by omega, hu⟩
  let r := (a - 1) % h
  have hr : r < h := Nat.mod_lt _ hh
  have hsplit : r + h * ((a - 1) / h) = a - 1 := Nat.mod_add_div (a - 1) h
  have hra : r < a := by omega
  let E := D.image (fun d => d - r)
  have he : shift r E = D := by
    ext d
    constructor
    · intro hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
      have := hmin j hj
      change r + (j - r) ∈ D
      rwa [show r + (j - r) = j by omega]
    · intro hd
      have := hmin d hd
      exact Finset.mem_image.mpr
        ⟨d - r, Finset.mem_image.mpr ⟨d, hd, rfl⟩, by omega⟩
  have hE : E ⊆ Finset.Icc 1 U := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have := hmin d hd
    exact Finset.mem_Icc.mpr
      ⟨by omega, (Nat.sub_le d r).trans (Finset.mem_Icc.mp (hsub hd)).2⟩
  have hEc : E.card = k := by
    rw [← shift_card r E, he, hcard]
  have hrow : E ∈ roster k t U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hE, hEc⟩, ?_, ?_⟩
    · intro p hpk
      have hp0 := (Finset.mem_filter.mp hpk).2.pos
      rw [← occupied_shift r E hp0, he]
      exact had p hpk
    · refine ⟨a - r, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
      · intro e he
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
        have := hmin d hd
        omega
      · change h ∣ (a - r) - 1
        exact ⟨(a - 1) / h, by omega⟩
  exact Finset.mem_image.mpr
    ⟨(E, r), Finset.mem_product.mpr ⟨hrow, Finset.mem_range.mpr hr⟩, he⟩

private theorem emit_minimum {k t U : ℕ} {w : Finset ℕ × ℕ} (hw : w ∈ copies k t U) :
    ∃ a ∈ emit w, (∀ d ∈ emit w, a ≤ d) ∧ (a - 1) % min t U = w.2 := by
  obtain ⟨hrow, hi⟩ := Finset.mem_product.mp hw
  obtain ⟨hp, _, a, ha, hmin, hdiv⟩ := Finset.mem_filter.mp hrow
  have ha1 := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hp).1 ha)).1
  have hi' := Finset.mem_range.mp hi
  refine ⟨w.2 + a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.add_le_add le_rfl (hmin e he)
  · rw [show w.2 + a - 1 = w.2 + (a - 1) by omega, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi']

theorem emit_inj (k t U : ℕ) :
    Set.InjOn emit (↑(copies k t U) : Set (Finset ℕ × ℕ)) := by
  intro w hw v hv he
  obtain ⟨a, ha, hma, hwa⟩ := emit_minimum (k := k) (t := t) (U := U) hw
  obtain ⟨b, hb, hmb, hvb⟩ := emit_minimum (k := k) (t := t) (U := U) hv
  rw [he] at ha hma
  have hab := le_antisymm (hma b hb) (hmb a ha)
  have hi : w.2 = v.2 := by rw [← hwa, ← hvb, hab]
  unfold emit at he
  rw [hi] at he
  exact Prod.ext (shift_injective v.2 he) hi

theorem family_extend (k t U : ℕ) :
    (copies k t U).image emit ⊆ family k (2 * U) := by
  intro D hD
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hD
  obtain ⟨hrow, hi⟩ := Finset.mem_product.mp hw
  obtain ⟨hp, had, _⟩ := Finset.mem_filter.mp hrow
  obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
  have hlt := (lt_min_iff.mp (Finset.mem_range.mp hi)).2
  change shift w.2 w.1 ∈ family k (2 * U)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp (hs he)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [shift_card, hc]
  · intro p hpk
    rw [occupied_shift w.2 w.1 (Finset.mem_filter.mp hpk).2.pos]
    exact had p hpk

end MasterPackage.HardyLittlewood.PrimeRoot
