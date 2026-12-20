import FRONTIER_PRIME.Expanded

/-! Any two continuations agree off their pole. Consequently the zero index
with analytic multiplicities and the unconditionally quantified product
statement are independent of the value supplied at 1. -/

namespace FrontierPrime.Expanded
open Filter NumberField TheEndOfRH
open scoped Topology
attribute [local instance] kFieldNumberField
set_option autoImplicit false

theorem continuation_eq_off_one {K : Type} [Field K] [NumberField K]
    (F G : DedekindContinuation K) : Set.EqOn F.value G.value ({1}ᶜ : Set ℂ) := by
  have hc : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp <;> norm_num
  refine (F.holomorphic.analyticOnNhd isOpen_compl_singleton).eqOn_of_preconnected_of_eventuallyEq
    (G.holomorphic.analyticOnNhd isOpen_compl_singleton) hc.isPreconnected h2 ?_
  have h : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    (Complex.continuous_re.tendsto 2).eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [h] with z hz
  rw [F.euler_agreement z hz, G.euler_agreement z hz]

private theorem strip_ne_one {z : ℂ} (hz : InCriticalStrip z) : z ≠ 1 := by
  intro he
  rw [he] at hz
  exact lt_irrefl _ hz.2

variable {m n : ℕ}

theorem zero_index_transport (F G : DedekindContinuation (KField m n)) :
    ∃ e : ZeroIndex F ≃ ZeroIndex G, ∀ i, zeroValue G (e i) = zeroValue F i := by
  let Z (H : DedekindContinuation (KField m n)) :=
    {z : ℂ // InCriticalStrip z ∧ H.value z = 0}
  have eq := continuation_eq_off_one F G
  let e : Z F ≃ Z G :=
    { toFun := fun z => ⟨z.val, z.property.1,
        (eq (strip_ne_one z.property.1)).symm.trans z.property.2⟩
      invFun := fun z => ⟨z.val, z.property.1,
        (eq (strip_ne_one z.property.1)).trans z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ho (z : Z F) : analyticOrderNatAt F.value z.val =
      analyticOrderNatAt G.value (e z).val := by
    have hu : F.value =ᶠ[𝓝 z.val] G.value :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds
        (show z.val ∈ ({1}ᶜ : Set ℂ) from strip_ne_one z.property.1)) (fun _ hx => eq hx)
    exact congrArg ENat.toNat (analyticOrderAt_congr hu)
  let B (H : DedekindContinuation (KField m n)) (z : Z H) :=
    Fin (analyticOrderNatAt H.value z.val)
  refine ⟨Equiv.sigmaCongr (β₁ := B F) (β₂ := B G) e (fun z => finCongr (ho z)), ?_⟩
  intro i
  rfl

theorem hadamard_transport (F G : DedekindContinuation (KField m n))
    (h : E09_HadamardProduct F) : E09_HadamardProduct G := by
  obtain ⟨Q, A, B, hc, hr, hp⟩ := h
  refine ⟨Q, A, B, ?_, hr, ?_⟩
  · intro z hz hne
    rw [hc z hz hne]
    unfold completed
    rw [continuation_eq_off_one F G (show z ∈ ({1}ᶜ : Set ℂ) from hne)]
  obtain ⟨e, he⟩ := zero_index_transport G F
  intro u hu x hx
  obtain ⟨V, hV, h⟩ := hp u hu x hx
  refine ⟨V, hV, ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨T.map e.symm.toEmbedding, ?_⟩
  intro S hS y hy
  have incl : T ⊆ S.map e.toEmbedding := by
    intro i hi
    exact Finset.mem_map.mpr ⟨e.symm i,
      hS (Finset.mem_map_of_mem e.symm.toEmbedding hi), e.apply_symm_apply i⟩
  have hmem := hT _ incl y hy
  simpa only [Finset.prod_map, Equiv.toEmbedding_apply, he] using hmem

theorem hadamard_iff_one_continuation (F : DedekindContinuation (KField m n)) :
    (∀ G : DedekindContinuation (KField m n), E09_HadamardProduct G) ↔
      E09_HadamardProduct F :=
  ⟨fun h => h F, fun h G => hadamard_transport F G h⟩

end FrontierPrime.Expanded
