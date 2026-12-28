import RoyalCourtWOB.Spine.Tower
import RoyalCourtWOB.Spine.Table

/-! Lift a deciding tower. The preservation input is restricted to
families registered in the ground model. Almost decisions suffice. -/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

def AlmostDecides (B : Family) : Prop :=
  ∀ t, ∃ s, B s ∧ (AlmostSubset s t ∨ AlmostSubset s tᶜ)

/-- The restriction to ground families matters even when all of their
elements are old. The predicate on families is a separate parameter. -/
def PreservesPPoints (old : Family) (ground : Family → Prop) : Prop :=
  ∀ B, ground B → FreeTraceUltra old B → TracePPoint B → AlmostDecides B

theorem FreeTraceUltra.tail_mem {old B : Family} (h : FreeTraceUltra old B)
    (tails : ∀ k : ℕ, old (Set.Ici k)) (k : ℕ) : B (Set.Ici k) := by
  rcases h.dichotomy _ (tails k) with ht | hc
  · exact ht
  · exfalso
    apply h.free _ hc
    apply (Set.finite_Iio k).subset
    intro n hn
    change ¬ k ≤ n at hn
    exact lt_of_not_ge hn

theorem FreeTraceUltra.shrink {old B : Family} (h : FreeTraceUltra old B)
    (tails : ∀ k : ℕ, old (Set.Ici k)) {s t : Set ℕ} (hs : B s)
    (ha : AlmostSubset s t) : ∃ v, B v ∧ v ⊆ t := by
  obtain ⟨k, hk⟩ := ha
  exact ⟨s ∩ Set.Ici k, h.both _ _ hs (h.tail_mem tails k), fun {n} hn => hk n hn.2 hn.1⟩

theorem decisions_of_almost {old B : Family} (h : FreeTraceUltra old B)
    (tails : ∀ k : ℕ, old (Set.Ici k)) (d : AlmostDecides B) : DecidesSubsets B := by
  intro t
  obtain ⟨s, hs, hd⟩ := d t
  rcases hd with ht | ht
  · obtain ⟨v, hv, hvt⟩ := h.shrink tails hs ht
    exact ⟨v, hv, Or.inl hvt⟩
  · obtain ⟨v, hv, hvt⟩ := h.shrink tails hs ht
    exact ⟨v, hv, Or.inr hvt⟩

variable {κ : Type u} [LinearOrder κ] {old : Family} {T : κ → Set ℕ}

/-- This statement is about sequences of arbitrary sets in the generated
family, including sequences and sets added after the tower was formed. -/
theorem generated_pPoint (H : TraceTower old T) (hb : CountableStageBounds κ) :
    TracePPoint (generated (towerFamily old T)) := by
  intro a ha
  have hw (n : ℕ) : ∃ i, AlmostSubset (T i) (a n) := by
    obtain ⟨s, hs, hsa⟩ := ha n
    obtain ⟨i, hi⟩ := hs.2
    exact ⟨i, hi.trans (AlmostSubset.of_subset hsa)⟩
  obtain ⟨j, hj⟩ := hb (fun n i => AlmostSubset (T i) (a n)) hw
  have hmem : towerFamily old T (T j) := ⟨H.stage j, j, AlmostSubset.refl (T j)⟩
  refine ⟨T j, (isBase_generated _).1 _ hmem, ?_⟩
  intro n
  obtain ⟨i, hij, hi⟩ := hj n
  exact (H.descending i j hij).trans hi

namespace Codes
noncomputable section

structure TowerCodes (M : Z → Prop) (old : Family) (T : κ → Set ℕ) (r : BaseRel) : Prop where
  tower : TraceTower old T
  order : OrdersBase old r
  tails : ∀ k : ℕ, old (Set.Ici k)
  base_mem : M (familyCode (towerFamily old T))
  order_mem : M (orderCode (towerFamily old T) r)

structure GroundTower (M : Z → Prop) (old : Family) (ground : Family → Prop)
    (T : κ → Set ℕ) (r : BaseRel) : Prop extends TowerCodes M old T r where
  bounds : CountableStageBounds κ
  registered : ground (towerFamily old T)
  preserves : PreservesPPoints old ground

variable {M : Z → Prop} {ground : Family → Prop} {r : BaseRel}

theorem GroundTower.decisions (d : GroundTower M old ground T r) :
    DecidesSubsets (towerFamily old T) := by
  have hf := freeTraceUltra_of_tower d.tower
  exact decisions_of_almost hf d.tails
    (d.preserves _ d.registered hf (pPoint_of_tower d.tower d.bounds))

theorem TowerCodes.of_decisions (d : TowerCodes M old T r) (h : ProjectionClosed M)
    (hd : DecidesSubsets (towerFamily old T)) :
    GroundData M old (towerFamily old T) r where
  old_ultra := freeTraceUltra_of_tower d.tower
  order := ordersBase_towerFamily T d.order
  preserved := fun t => Or.inr (hd t)
  base_mem := d.base_mem
  order_mem := d.order_mem
  generated_mem := h.generated_mem d.base_mem

theorem GroundTower.data (d : GroundTower M old ground T r) (h : ProjectionClosed M) :
    GroundData M old (towerFamily old T) r :=
  d.toTowerCodes.of_decisions h d.decisions

/-- All four properties refer to the displayed upward closure. -/
theorem GroundTower.lift (d : GroundTower M old ground T r) (h : ProjectionClosed M) :
    M (familyCode (generated (towerFamily old T))) ∧
    Ultra (generated (towerFamily old T)) ∧ Free (generated (towerFamily old T)) ∧
    TracePPoint (generated (towerFamily old T)) := by
  have hf := freeTraceUltra_of_tower d.tower
  have hb : DirectedFreeBase (towerFamily old T) :=
    { nonempty := ⟨Set.univ, hf.top⟩
      infinite := hf.free
      directed := fun s t hs ht => ⟨s ∩ t, hf.both s t hs ht, by intro x hx; exact hx⟩ }
  exact ⟨h.generated_mem d.base_mem, ultra_generated hb d.decisions,
    free_generated hf.free, generated_pPoint d.tower d.bounds⟩

end
end Codes
end RoyalCourtWOB
