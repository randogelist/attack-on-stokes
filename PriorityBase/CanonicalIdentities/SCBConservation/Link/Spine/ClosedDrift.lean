import SCBGoal02.Spine.Drift
import Mathlib.Topology.Compactness.Compact

/-!
At a fixed time, strict control of enstrophy on the preceding compact
interval persists in a neighborhood of the datum. Hence any rate strictly
below a proposed floor remains a witness against that floor nearby.
-/
set_option autoImplicit false
namespace SCBConservation.Link
open Set SCBGoal02 MethbokeAddon.EhrenfestObstruction

theorem open_below {X : Type} [TopologicalSpace X] (e : X → ℝ → ℝ)
    (he : Continuous (fun p : X × ℝ => e p.1 (max 0 p.2))) (m : ℕ) (t : ℝ) :
    IsOpen {x : X | below (e x) m t} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change below (e x) m t at hx
  let W := {p : X × ℝ | e p.1 (max 0 p.2) < (m : ℝ) + 1}
  have ho : IsOpen W := isOpen_lt he continuous_const
  have hsub : ({x} : Set X) ×ˢ Icc (0 : ℝ) t ⊆ W := by
    rintro ⟨y, s⟩ ⟨hy, hs⟩
    change y = x at hy
    subst y
    change e x (max 0 s) < (m : ℝ) + 1
    rw [max_eq_right hs.1]
    exact hx.2 s hs.1 hs.2
  obtain ⟨u, v, hu, _, hxu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  refine Filter.mem_of_superset (hu.mem_nhds (hxu (mem_singleton x))) ?_
  intro y hy
  refine ⟨hx.1, ?_⟩
  intro s hs hst
  have hprod : (y, s) ∈ u ×ˢ v := ⟨hy, htv ⟨hs, hst⟩⟩
  have hw : e y (max 0 s) < (m : ℝ) + 1 := huv hprod
  rw [max_eq_right hs] at hw
  exact hw

/-- The superlevel set of the capped rate infimum is closed. No uniformity
in the cutoff or a bound on the time of a potential violation is required. -/
theorem closed_floor {X : Type} [TopologicalSpace X] (ν : ℝ) (hν : 0 < ν)
    (a : X → SmoothDatum) (r δ : ℝ) (m n : ℕ)
    (he : Continuous (fun p : X × ℝ => canonicalEnstrophy ν hν (a p.1) n (max 0 p.2)))
    (hd : ∀ t : ℝ, 0 ≤ t → Continuous (fun x : X => canonicalDrift ν hν (a x) r n t)) :
    IsClosed {x : X | δ ≤ floorAt ν hν (a x) r m n} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ δ ≤ floorAt ν hν (a x) r m n at hx
  obtain ⟨z, hz, hlt⟩ : ∃ z ∈ rates ν hν (a x) r m n, z < δ := by
    by_contra hn
    apply hx
    unfold floorAt
    refine le_csInf ⟨1, Or.inl rfl⟩ ?_
    intro z hz
    exact le_of_not_gt (fun h => hn ⟨z, hz, h⟩)
  rcases hz with h | ⟨t, ht, h⟩
  · rw [h] at hlt
    refine Filter.mem_of_superset (isOpen_univ.mem_nhds (mem_univ x)) ?_
    intro y _ hy
    change δ ≤ floorAt ν hν (a y) r m n at hy
    exact (not_le_of_gt hlt) (hy.trans (floor_le_one ν hν (a y) r m n))
  · rw [h] at hlt
    have hb := open_below (fun y : X => canonicalEnstrophy ν hν (a y) n) he m t
    have hr : IsOpen {y : X | max 0 (-canonicalDrift ν hν (a y) r n t) < δ} :=
      isOpen_lt (continuous_const.max (hd t ht.1).neg) continuous_const
    refine Filter.mem_of_superset ((hb.inter hr).mem_nhds ?_) ?_
    · exact ⟨ht, hlt⟩
    rintro y ⟨hy, hylt⟩ hδ
    change δ ≤ floorAt ν hν (a y) r m n at hδ
    change max 0 (-canonicalDrift ν hν (a y) r n t) < δ at hylt
    have hm : max 0 (-canonicalDrift ν hν (a y) r n t) ∈ rates ν hν (a y) r m n :=
      Or.inr ⟨t, hy, rfl⟩
    exact (not_le_of_gt hylt) (hδ.trans (csInf_le (rates_bdd ν hν (a y) r m n) hm))

end SCBConservation.Link
