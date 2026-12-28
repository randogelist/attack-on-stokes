import RoyalCourtContinuum.main
import RoyalCourtContinuum.Projection.Spine.Pointwise
import RoyalCourtContinuum.Projection.Spine.Separation

/-! Universal projections and the continuum function. Ordinary projection
at every infinite cardinal is equivalent to GCH. Finite dependence or
simultaneous correctness gives an exact single-cardinal test. -/
set_option autoImplicit false
namespace RoyalCourtContinuum
noncomputable section
open scoped Cardinal
open Projection
universe u

/-- At one successor, unrestricted projections test a double power equality. -/
theorem ROYAL_COURT_PROJECTION_AT {α β : Type u} [Infinite α] [Infinite β]
    (hs : #β = Order.succ (#α)) :
    UniversalProjection α β ↔
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) =
        (2 : Cardinal.{u}) ^ (Order.succ (#α)) :=
  (universal_iff_step hs).trans (step_iff_eq _)

/-- Finite range alone imposes no extra requirement on existence. -/
theorem ROYAL_COURT_FINITE_POINTWISE_AT {α β : Type u} [Infinite α] [Infinite β]
    (hs : #β = Order.succ (#α)) :
    FinitePointwise α β ↔
      (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #α) =
        (2 : Cardinal.{u}) ^ (Order.succ (#α)) := by
  obtain ⟨e⟩ := (Cardinal.le_def α β).mp ((Order.lt_succ (#α)).le.trans_eq hs.symm)
  exact (pointwise_iff_universal e).trans (ROYAL_COURT_PROJECTION_AT hs)

/-- Two consecutive universal projections force local GCH at the lower cardinal. -/
theorem ROYAL_COURT_ADJACENT_PROJECTIONS (κ : Cardinal.{u}) (hk : Cardinal.aleph0 ≤ κ)
    (h : UniversalProjection κ.out (Order.succ κ).out)
    (h' : UniversalProjection (Order.succ κ).out (Order.succ (Order.succ κ)).out) :
    (2 : Cardinal.{u}) ^ κ = Order.succ κ :=
  gch_of_adjacent ((universal_at_iff_step κ hk).mp h)
    ((universal_at_iff_step (Order.succ κ) (hk.trans (Order.lt_succ κ).le)).mp h')

/-- GCH in this universe, expressed by the order of the quantifiers V, U, f. -/
theorem ROYAL_COURT_UNIVERSAL_PROJECTION_IFF_GCH :
    (∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ →
      ∃ V : Ultrafilter (Order.succ κ).out, ∀ U : Ultrafilter κ.out,
        ∃ f : (Order.succ κ).out → κ.out, V.map f = U) ↔
    (∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ → (2 : Cardinal.{u}) ^ κ = Order.succ κ) := by
  constructor
  · intro h κ hk
    exact ROYAL_COURT_ADJACENT_PROJECTIONS κ hk (h κ hk)
      (h (Order.succ κ) (hk.trans (Order.lt_succ κ).le))
  · intro h κ hk
    exact (universal_at_iff_step κ hk).mpr (step_of_gch (h κ hk))

/-- This correspondence holds for the very same source V. -/
theorem ROYAL_COURT_REGULAR_SAMPLING (α : Type u) [Infinite α] {β : Type u}
    (V : Ultrafilter β) :
    (SamplesAt α V ↔ TestRegular α V) ∧
    (FiniteApproximation α V ↔ TestRegular α V) ∧
    (TestRegular α V → UniversalOn α V) :=
  ⟨samples_iff_regular V, approx_iff_regular V, fun h => universal_of_samples (samples_of_regular h)⟩

/-- The order alone gives the least infinite number of indices required.
All three realizations are existential and may use different witnesses. -/
theorem ROYAL_COURT_SAMPLING_THRESHOLD (α β : Type u) [Infinite α] [Infinite β] :
    (CoherentSampler α β ↔ ∀ x : Court α, #(Set.Iic x) ≤ #β) ∧
    (WindowProjection α β ↔ CoherentSampler α β) ∧
    (FiniteCover α β ↔ CoherentSampler α β) := by
  have hg := ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY α
  refine ⟨sampler_iff_size.trans ?_, window_iff_size.trans sampler_iff_size.symm,
    cover_iff_size.trans sampler_iff_size.symm⟩
  constructor
  · intro h x
    exact (hg.2 (show #(Set.Iic x) ∈ coneSizes (Court α) from ⟨x,rfl⟩)).trans h
  · intro h
    obtain ⟨x,hx⟩ := hg.1
    exact hx.symm.trans_le (h x)

/-- A finite-test projection for β exists precisely when the Court on α
has no chain of type |β|⁺ with one more last element. -/
theorem ROYAL_COURT_WINDOW_IFF_NO_EXTRA_POINT (α β : Type u) [Infinite α] [Infinite β] :
    WindowProjection α β ↔
      ¬ Nonempty (((Order.succ (#β)).ord + 1).ToType ↪o Court α) := by
  rw [window_iff_size, ROYAL_COURT_SUCCESSOR_CHAIN_IFF, Order.succ_le_iff, not_lt]

theorem ROYAL_COURT_LOCAL_GCH_IFF_SAMPLING {α β : Type u} [Infinite α] [Infinite β]
    (hs : #β = Order.succ (#α)) :
    (2 : Cardinal.{u}) ^ #α = Order.succ (#α) ↔ CoherentSampler α β := by
  rw [sampler_iff_size, hs]
  exact ⟨fun h => h.le, fun h => le_antisymm h (Order.succ_le_iff.mpr (Cardinal.cantor _))⟩

theorem ROYAL_COURT_LOCAL_GCH_IFF_WINDOW {α β : Type u} [Infinite α] [Infinite β]
    (hs : #β = Order.succ (#α)) :
    (2 : Cardinal.{u}) ^ #α = Order.succ (#α) ↔ WindowProjection α β :=
  (ROYAL_COURT_LOCAL_GCH_IFF_SAMPLING hs).trans
    (ROYAL_COURT_SAMPLING_THRESHOLD α β).2.1.symm

theorem ROYAL_COURT_LOCAL_GCH_IFF_FINITE_COVER {α β : Type u} [Infinite α] [Infinite β]
    (hs : #β = Order.succ (#α)) :
    (2 : Cardinal.{u}) ^ #α = Order.succ (#α) ↔ FiniteCover α β :=
  (ROYAL_COURT_LOCAL_GCH_IFF_SAMPLING hs).trans
    (ROYAL_COURT_SAMPLING_THRESHOLD α β).2.2.symm


/-- With an ordinary universal source, one extra chain point forces a
plateau above β, rules out every finite-test realization at this step
and rules out ordinary universality at the next step. -/
theorem ROYAL_COURT_PROJECTION_OBSTRUCTION {α β γ : Type u}
    [Infinite α] [Infinite β] [Infinite γ]
    (hs : #β = Order.succ (#α)) (ht : #γ = Order.succ (#β))
    (hu : UniversalProjection α β)
    (hc : Nonempty (((Order.succ (Order.succ (#α))).ord + 1).ToType ↪o Court α)) :
    FinitePointwise α β ∧ ¬ WindowProjection α β ∧
    (2 : Cardinal.{u}) ^ #β = (2 : Cardinal.{u}) ^ #γ ∧ ¬ UniversalProjection β γ := by
  have he := (ROYAL_COURT_PROJECTION_AT hs).mp hu
  have hle : #γ ≤ (2 : Cardinal.{u}) ^ #α := by
    rw [ht,hs]
    exact (ROYAL_COURT_SUCCESSOR_CHAIN_IFF α _).mp hc
  have hflat : (2 : Cardinal.{u}) ^ #β = (2 : Cardinal.{u}) ^ #γ := by
    apply le_antisymm
    · exact Cardinal.power_le_power_left two_ne_zero ((Order.lt_succ (#β)).le.trans_eq ht.symm)
    · rw [← hs] at he
      exact (Cardinal.power_le_power_left two_ne_zero hle).trans_eq he
  refine ⟨(ROYAL_COURT_FINITE_POINTWISE_AT hs).mpr he, ?_, hflat, ?_⟩
  · intro hw
    exact (ROYAL_COURT_GCH_AT α).mp ((ROYAL_COURT_LOCAL_GCH_IFF_WINDOW hs).mpr hw) hc
  · intro hn
    have hlt := strict_of_step ((universal_iff_step ht).mp hn)
    rw [← ht] at hlt
    exact (ne_of_lt hlt) hflat

/-- A statement about binary colorings of the natural numbers. -/
theorem ROYAL_COURT_CH_IFF_FINITE_COVER :
    (2 : Cardinal.{0}) ^ Cardinal.aleph0 = Cardinal.aleph 1 ↔
    ∃ f : (Cardinal.aleph.{0} 1).out → ℕ → ℕ, (∀ i, (Set.range (f i)).Finite) ∧
      ∀ A : Set ℕ, ∃ i, f i ⁻¹' A = A := by
  letI : Infinite (Cardinal.aleph.{0} 1).out :=
    Cardinal.infinite_iff.mpr (by rw [Cardinal.mk_out]; exact Cardinal.aleph0_le_aleph _)
  have hs : #((Cardinal.aleph.{0} 1).out) = Order.succ (#ℕ) := by
    rw [Cardinal.mk_out, Cardinal.mk_nat, Cardinal.succ_aleph0]
  have h := ROYAL_COURT_LOCAL_GCH_IFF_FINITE_COVER hs
  rw [Cardinal.mk_nat, Cardinal.succ_aleph0] at h
  exact h

theorem ROYAL_COURT_FINITE_COVER_IFF_NO_OMEGA_TWO_PLUS_ONE :
    FiniteCover ℕ (Cardinal.aleph.{0} 1).out ↔
      ¬ Nonempty ((Ordinal.omega.{0} 2 + 1).ToType ↪o Court ℕ) := by
  have h := ROYAL_COURT_GCH_AT ℕ
  have he : (Order.succ (Cardinal.aleph.{0} 1)).ord = Ordinal.omega 2 := by
    rw [Cardinal.succ_aleph, one_add_one_eq_two, Cardinal.ord_aleph]
  rw [Cardinal.mk_nat, Cardinal.succ_aleph0, he] at h
  exact ROYAL_COURT_CH_IFF_FINITE_COVER.symm.trans h

end
end RoyalCourtContinuum
