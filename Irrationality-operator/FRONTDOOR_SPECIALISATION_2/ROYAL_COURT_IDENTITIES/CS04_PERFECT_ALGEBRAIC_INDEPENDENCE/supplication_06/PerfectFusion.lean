import FRONTDOOR_SPECIALISATION_2.ROYAL_COURT_IDENTITIES.CS04_PERFECT_ALGEBRAIC_INDEPENDENCE.supplication_05.PolynomialSchedule

/-! CS04: branch limits, relation avoidance and the perfect-fusion provider.
Prepared theorem source; no native verification or evidence promotion. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.RoyalCourt

open NumberTheory.FrontdoorSpecialisation2
open Set Function Topology TopologicalSpace Filter
open scoped ENNReal Topology
universe u

/-- All branch limits lie in every closed positive-level patch. -/
theorem cs04_branch_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    (L : ∀ n, RCFusionLevel X n)
    (hNest : ∀ n (i : RCBinaryNodes n × Bool),
      closure ((L (n+1)).patch i) ⊆ (L n).patch i.1)
    (ε : ℕ → ℝ≥0∞) (hlim : Tendsto ε atTop (𝓝 0))
    (hDiam : ∀ n i, Metric.ediam (closure ((L (n+1)).patch i)) ≤ ε n)
    (x : ℕ → Bool) :
    ∃ z : X, ∀ n, z ∈ closure ((L (n+1)).patch (rcBinaryPrefix x (n+1))) := by
  let A (n : ℕ) := closure ((L (n+1)).patch (rcBinaryPrefix x (n+1)))
  have ha : Antitone A := by
    apply antitone_nat_of_succ_le
    intro n
    exact (hNest (n+1) (rcBinaryPrefix x (n+2))).trans subset_closure
  let v (n : ℕ) := ((L (n+1)).inhabited (rcBinaryPrefix x (n+1))).some
  have hv (n : ℕ) : v n ∈ A n :=
    subset_closure ((L (n+1)).inhabited (rcBinaryPrefix x (n+1))).some_mem
  have hmem (n m : ℕ) (hm : n ≤ m) : v m ∈ A n := ha hm (hv m)
  have hc : CauchySeq v := by
    refine EMetric.cauchySeq_iff_le_tendsto_0.mpr ⟨ε, ?_, hlim⟩
    intro n m N hn hm
    exact Metric.edist_le_of_ediam_le (hmem N n hn) (hmem N m hm)
      (hDiam N (rcBinaryPrefix x (N+1)))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,?_⟩
  intro n
  have hzn : z ∈ closure (A n) := by
    apply mem_closure_of_tendsto hz
    rw [eventually_atTop]
    exact ⟨n, fun m hm => hmem n m hm⟩
  have hclosed : IsClosed (A n) := isClosed_closure
  rw [hclosed.closure_eq] at hzn
  exact hzn

/-- Countable Mycielski-type avoidance on a nonempty complete metric
carrier with no isolated points, realized by one continuous injection. -/
theorem cs04_countable_fusion {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (htwo : ∀ U : Set X, IsOpen U → U.Nonempty → U.Nontrivial)
    (R : ℕ → RCClosedRelation X) :
    ∃ g : (ℕ → Bool) → X, Continuous g ∧ Injective g ∧
      ∀ k : ℕ, ∀ x : Fin (R k).arity → (ℕ → Bool),
        Injective x → (fun a => g (x a)) ∉ (R k).bad := by
  classical
  obtain ⟨ε, _, hε', hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have hε := fun n => (hε' n).1
  obtain ⟨L, hNest, hDiam, hAvoid⟩ := cs04_fusion_levels htwo R ε hε
  choose g hg using fun x : ℕ → Bool => cs04_branch_limit L hNest ε hlim hDiam x
  have hcont : Continuous g := by
    rw [Metric.continuous_iff']
    intro x δ hδ
    obtain ⟨N,hN⟩ := (ENNReal.tendsto_atTop_zero.mp hlim)
      (ENNReal.ofReal (δ/2)) (by simp [half_pos hδ])
    have hd : ε N < ENNReal.ofReal δ := by
      apply lt_of_le_of_lt (hN N le_rfl)
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
    have hC : PiNat.cylinder x (N+1) ∈ 𝓝 x :=
      (PiNat.isOpen_cylinder (fun _ : ℕ => Bool) x (N+1)).mem_nhds (PiNat.self_mem_cylinder x (N+1))
    filter_upwards [hC] with y hy
    have he := cs04_prefix_eq_of_agree (N+1) (PiNat.mem_cylinder_iff.mp hy)
    have hgy := hg y N
    rw [he] at hgy
    have hdist : edist (g y) (g x) ≤ ε N :=
      Metric.edist_le_of_ediam_le hgy (hg x N)
        (hDiam N (rcBinaryPrefix x (N+1)))
    have hh := hdist.trans_lt hd
    rw [edist_dist] at hh
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hh
  have hinj : Injective g := by
    intro x y he
    have heq (n : ℕ) : rcBinaryPrefix x (n+1) = rcBinaryPrefix y (n+1) := by
      by_contra hne
      have hsep := (L (n+1)).separated hne
      exact Set.disjoint_left.mp hsep (hg x n) (by rw [he]; exact hg y n)
    funext i
    exact cs04_agree_of_prefix_eq (i+1) (heq i) i (Nat.lt_succ_self i)
  refine ⟨g,hcont,hinj,?_⟩
  intro k x hx
  obtain ⟨m,hm,hpos,hsep⟩ := cs04_prefix_separates_tuple x hx k
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  let j : Fin (R k).arity ↪ RCBinaryNodes (n+1) :=
    ⟨fun a => rcBinaryPrefix (x a) (n+1),hsep⟩
  exact hAvoid n k hm j (fun a => g (x a)) (fun a => hg (x a) n)

/-- An open nonempty subset of a Cantor carrier has two distinct points.
Use an unused binary coordinate after a basic cylinder. -/
theorem cs04_cantor_open_nontrivial {Q : Set ℝ} (hQ : RCCantorCopy Q)
    (U : Set Q) (ho : IsOpen U) (hne : U.Nonempty) : U.Nontrivial := by
  classical
  obtain ⟨e⟩ := hQ.cantor
  obtain ⟨x,hx⟩ := hne
  let a := e.symm x
  have ha : a ∈ e ⁻¹' U := by
    change e (e.symm x) ∈ U
    simpa only [e.apply_symm_apply] using hx
  obtain ⟨V,⟨b,n,rfl⟩,haV,hVU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).mem_nhds_iff.mp
      ((ho.preimage e.continuous).mem_nhds ha)
  let a' : ℕ → Bool := Function.update a n (!(a n))
  have ha' : a' ∈ PiNat.cylinder b n := by
    intro i hi
    change Function.update a n (!(a n)) i = b i
    rw [Function.update_of_ne (ne_of_lt hi)]
    exact haV i hi
  have hne' : a' ≠ a := by
    intro hh
    have h := congrFun hh n
    change Function.update a n (!(a n)) n = a n at h
    rw [Function.update_self] at h
    cases hval : a n <;> simp [hval] at h
  refine ⟨e a',hVU ha',x,hx,?_⟩
  intro he
  apply hne'
  apply e.injective
  change e a' = e (e.symm x)
  simpa only [e.apply_symm_apply] using he

/-- Exact CS04 fusion provider, from the frozen countable-relation packet.
No explicit research-provider premise is left in this declaration. -/
theorem cs04_perfectFusion_native (K : Type u) [Field K] [Algebra K ℂ] [Countable K] :
    CS04PerfectFusion K := by
  classical
  intro F Q hQ hND
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hQ.compact
  letI : Nonempty Q := ⟨⟨(cs04_cantor_nonempty hQ).some,
    (cs04_cantor_nonempty hQ).some_mem⟩⟩
  obtain ⟨r,hr⟩ := cs04_polynomial_schedule K
  let R (k : ℕ) : RCClosedRelation Q := cs04_closed_relation K F Q hND (r k)
  obtain ⟨g,hg,hi,ha⟩ := cs04_countable_fusion
    (cs04_cantor_open_nontrivial hQ) R
  let f : (ℕ → Bool) → ℝ := fun x => (g x).val
  have hf : Continuous f := continuous_subtype_val.comp hg
  have hfi : Injective f := Subtype.val_injective.comp hi
  let P := range f
  have hPQ : P ⊆ Q := by
    rintro z ⟨x,rfl⟩
    exact (g x).property
  have hP : RCCantorCopy P := cs04_cantorCopy_range f hf hfi
  refine ⟨P,hPQ,hP,?_⟩
  apply cs04_independent_of_finite_block_avoidance K F hPQ (cs04_cantor_nonempty hP)
  intro n hn p hp t ht htP
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨k,hk⟩ := hr ⟨m,⟨p,hp⟩⟩
  have hrel : R k = cs04_closed_relation K F Q hND ⟨m,⟨p,hp⟩⟩ := by
    dsimp [R]
    rw [hk]
  have hpre (i : Fin (m+1)) : ∃ x : ℕ → Bool, g x = t i := by
    obtain ⟨x,hx⟩ := htP i
    exact ⟨x,Subtype.ext hx⟩
  choose x hx using hpre
  have hxi : Injective x := by
    intro a b hab
    apply ht
    rw [← hx a, ← hx b, hab]
  have h := ha k
  rw [hrel] at h
  have hbad := h x hxi
  change (fun a => g (x a)) ∉ rcBlockZeroSet K F Q (m+1) p at hbad
  rw [show (fun a => g (x a)) = t from funext hx] at hbad
  exact hbad

end NumberTheory.FrontdoorSpecialisation2.RoyalCourt
