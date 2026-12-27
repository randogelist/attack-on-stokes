import FRONTIER10C.BorelPartition.Spine.Statements

/-! Coordinatewise stabilization and a continuous decoder on the ambient space. -/

namespace FRONTIER10C.BorelPartition

open TopologicalSpace

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

section
open Filter Topology

/-- Follow a nested system of refinements, stabilizing both coordinates.
The continuous labels decode the first coordinate alone. -/
theorem fusion_copy_of_coordinate {I S : Type} [TopologicalSpace I] [DiscreteTopology I]
    {F : Set ((ℕ → I) × (ℕ → ℕ))} (hF : IsClosed F) (s0 : S)
    (R : S → Set ((ℕ → I) × (ℕ → ℕ))) (pt : S → ((ℕ → I) × (ℕ → ℕ)))
    (hp : ∀ s, pt s ∈ R s) (hsub : ∀ s, R s ⊆ F)
    (step : ℕ → S → I → S) (read : S → (ℕ → I) → I)
    (hc : ∀ s, Continuous (read s))
    (hnest : ∀ k s i, R (step k s i) ⊆ R s)
    (hread : ∀ k s i z, z ∈ R (step k s i) → read s z.1 = i)
    (hfix : ∀ k s i z, z ∈ R (step k s i) →
      z.1 k = (pt (step k s i)).1 k ∧ z.2 k = (pt (step k s i)).2 k) :
    ClosedCopy (Prod.fst '' F) := by
  letI : TopologicalSpace S := ⊥
  letI : DiscreteTopology S := ⟨rfl⟩
  have hstep (k : ℕ) : Continuous (fun p : S × I => step k p.1 p.2) :=
    continuous_of_discreteTopology
  let run : (ℕ → I) → ℕ → S :=
    fun x => Nat.rec (motive := fun _ => S) s0 (fun k s => step k s (x k))
  have hrun (k : ℕ) : Continuous (fun x => run x k) := by
    induction k with
    | zero =>
      change Continuous (fun _ : ℕ → I => s0)
      exact continuous_const
    | succ k ih =>
      exact (hstep k).comp (ih.prodMk (continuous_apply (A := fun _ : ℕ => I) k))
  let points := fun (x : ℕ → I) (n : ℕ) => pt (run x n)
  let enc := fun (x : ℕ → I) (k : ℕ) => (points x (k+1)).1 k
  let wit := fun (x : ℕ → I) (k : ℕ) => (points x (k+1)).2 k
  have henc : Continuous enc := by
    refine continuous_pi fun k => ?_
    have h : Continuous (fun s : S => (pt s).1 k) := continuous_of_discreteTopology
    exact h.comp (hrun (k+1))
  have hinside (x : ℕ → I) (k n : ℕ) (hn : k+1 ≤ n) :
      points x n ∈ R (step k (run x k) (x k)) := by
    have hmono : Antitone (fun m => R (run x m)) :=
      antitone_nat_of_succ_le fun m => hnest m (run x m) (x m)
    exact (hmono hn : R (run x n) ⊆ R (run x (k+1))) (hp (run x n))
  have hstable (x : ℕ → I) (k n : ℕ) (hn : k+1 ≤ n) :
      (points x n).1 k = enc x k ∧ (points x n).2 k = wit x k :=
    hfix k (run x k) (x k) (points x n) (hinside x k n hn)
  have hlim (x : ℕ → I) : Tendsto (points x) atTop (𝓝 (enc x, wit x)) := by
    have hu : Tendsto (fun n => (points x n).1) atTop (𝓝 (enc x)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      exact tendsto_atTop_of_eventually_const (i₀ := k+1) fun n hn => (hstable x k n hn).1
    have hv : Tendsto (fun n => (points x n).2) atTop (𝓝 (wit x)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      exact tendsto_atTop_of_eventually_const (i₀ := k+1) fun n hn => (hstable x k n hn).2
    exact hu.prodMk_nhds hv
  have hmem (x : ℕ → I) : (enc x, wit x) ∈ F :=
    hF.mem_of_tendsto (hlim x) (Eventually.of_forall fun n => hsub (run x n) (hp _))
  have hcode (x : ℕ → I) (k : ℕ) : read (run x k) (enc x) = x k := by
    have hl : Tendsto (fun n => read (run x k) (points x n).1) atTop
        (𝓝 (read (run x k) (enc x))) :=
      ((hc (run x k)).tendsto (enc x)).comp (hlim x).fst_nhds
    refine tendsto_nhds_unique hl (tendsto_atTop_of_eventually_const (i₀ := k+1) ?_)
    exact fun n hn => hread k (run x k) (x k) (points x n) (hinside x k n hn)
  -- The decoder works on the whole ambient space. The state is locally constant.
  have hlocal (q : (ℕ → I) → S) (hq : Continuous q) :
      Continuous (fun y => read (q y) y) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have he : ∀ᶠ z in 𝓝 y, q z = q y :=
      ((isOpen_discrete ({q y} : Set S)).preimage hq).mem_nhds (x := y) rfl
    refine ((hc (q y)).continuousAt (x := y)).congr ?_
    filter_upwards [he] with z hz
    change read (q y) z = read (q z) z
    rw [hz]
  let scan : (ℕ → I) → ℕ → S :=
    fun y => Nat.rec (motive := fun _ => S) s0 (fun k s => step k s (read s y))
  have hscan (k : ℕ) : Continuous (fun y => scan y k) := by
    induction k with
    | zero =>
      change Continuous (fun _ : ℕ → I => s0)
      exact continuous_const
    | succ k ih => exact (hstep k).comp (ih.prodMk (hlocal _ ih))
  let dec := fun (y : ℕ → I) (k : ℕ) => read (scan y k) y
  have hdec : Continuous dec := continuous_pi fun k => hlocal _ (hscan k)
  have hleft : Function.LeftInverse dec enc := by
    intro x
    have heq (k : ℕ) : scan (enc x) k = run x k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change step k (scan (enc x) k) (read (scan (enc x) k) (enc x)) =
          step k (run x k) (x k)
        rw [ih, hcode]
    funext k
    change read (scan (enc x) k) (enc x) = x k
    rw [heq, hcode]
  refine ⟨enc, hleft.isClosedEmbedding hdec henc, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨(enc x, wit x), hmem x, rfl⟩

/-- The original prefix version follows by taking the last index of the prefix. -/
theorem fusion_copy {I S : Type} [TopologicalSpace I] [DiscreteTopology I]
    {F : Set ((ℕ → I) × (ℕ → ℕ))} (hF : IsClosed F) (s0 : S)
    (R : S → Set ((ℕ → I) × (ℕ → ℕ))) (pt : S → ((ℕ → I) × (ℕ → ℕ)))
    (hp : ∀ s, pt s ∈ R s) (hsub : ∀ s, R s ⊆ F)
    (step : ℕ → S → I → S) (read : S → (ℕ → I) → I)
    (hc : ∀ s, Continuous (read s))
    (hnest : ∀ k s i, R (step k s i) ⊆ R s)
    (hread : ∀ k s i z, z ∈ R (step k s i) → read s z.1 = i)
    (hfix : ∀ k s i z, z ∈ R (step k s i) → ∀ j : ℕ, j ≤ k →
      z.1 j = (pt (step k s i)).1 j ∧ z.2 j = (pt (step k s i)).2 j) :
    ClosedCopy (Prod.fst '' F) := by
  exact fusion_copy_of_coordinate hF s0 R pt hp hsub step read hc hnest hread
    (fun k s i z hz => hfix k s i z hz k le_rfl)

end

end
end FRONTIER10C.BorelPartition
