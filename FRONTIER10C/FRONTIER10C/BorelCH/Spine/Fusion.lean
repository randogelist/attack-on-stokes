import FRONTIER10C.BorelCH.Spine.Avoidance
import FRONTIER10C.BorelCH.Spine.Prefix

namespace FRONTIER10C.BorelCH

open Filter Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {I : Type}

/-- Fix one output letter and one witness digit at the same level. -/
def child (w : W I → ℕ → ℕ) (n : ℕ) (A : Set (W I)) (a : I) (b : ℕ) :
    Set (W I) :=
  {y | y ∈ digitSlice n A a ∧ w y n = b}

/-- Choose distinct next letters and a surviving witness digit for each one.
The arbitrary values on captured states make the recursion total. -/
theorem branches (hI : Cardinal.mk I = Cardinal.aleph 2)
    (w : W I → ℕ → ℕ) (n : ℕ) (A : Set (W I)) :
    ∃ (f : I → I) (b : I → ℕ), ¬ Captured n A →
      Function.Injective f ∧ ∀ i : I, ¬ Captured (n + 1) (child w n A (f i) (b i)) := by
  classical
  by_cases h : Captured n A
  · exact ⟨id, fun _ => 0, fun hf => (hf h).elim⟩
  obtain ⟨f, hin, hf⟩ := large_embedding hI (large_next h)
  have hb (i : I) : ∃ b : ℕ, ¬ Captured (n + 1) (child w n A (f i) b) :=
    free_witness_digit (A := digitSlice n A (f i)) (n := n + 1)
      (hf i) (fun x => w x n)
  choose b hb' using hb
  exact ⟨f, b, fun _ => ⟨hin, hb'⟩⟩

/-- Fuse along every input word. The selected witnesses need no regularity.
Their coordinatewise limit supplies a witness in the closed set. -/
theorem fuse [TopologicalSpace I] [DiscreteTopology I]
    (hI : Cardinal.mk I = Cardinal.aleph 2)
    {A : Set (W I)} (ha : ¬ Captured 0 A)
    {F : Set (W I × (ℕ → ℕ))} (hF : IsClosed F)
    (w : W I → ℕ → ℕ) (hw : ∀ x ∈ A, (x, w x) ∈ F) :
    ∃ e : W I → W I, PrefixIso e ∧ ∀ x, ∃ t, (e x, t) ∈ F := by
  classical
  choose f b h using branches hI w
  let step := fun (n : ℕ) (R : Set (W I)) (a : I) =>
    child w n R (f n R a) (b n R a)
  let run : W I → ℕ → Set (W I) := fun x =>
    Nat.rec (motive := fun _ => Set (W I)) A (fun n R => step n R (x n))
  let e : W I → W I := fun x n => f n (run x n) (x n)
  let v : W I → ℕ → ℕ := fun x n => b n (run x n) (x n)
  have hs (x : W I) (n : ℕ) :
      run x (n + 1) = child w n (run x n) (e x n) (v x n) := rfl
  have free (x : W I) (n : ℕ) : ¬ Captured n (run x n) := by
    induction n with
    | zero => exact ha
    | succ n ih => exact (h n (run x n) ih).2 (x n)
  have same (x y : W I) (n : ℕ) :
      (∀ k : ℕ, k < n → x k = y k) → run x n = run y n := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro hp
      change step n (run x n) (x n) = step n (run y n) (y n)
      rw [ih (fun k hk => hp k (Nat.lt_succ_of_lt hk)), hp n (Nat.lt_succ_self n)]
  refine ⟨e, ?_, ?_⟩
  · intro x y n hp
    change f n (run x n) (x n) = f n (run y n) (y n) ↔ x n = y n
    rw [same x y n hp]
    exact (h n (run y n) (free y n)).1.eq_iff
  · intro x
    have hm : Antitone (run x) := antitone_nat_of_succ_le fun n => by
      rw [hs x n]
      exact fun _ hy => hy.1.1
    have hpt (n : ℕ) : ∃ y, y ∈ run x n := free_nonempty (free x n)
    choose p hp using hpt
    have mem (n : ℕ) : (p n, w (p n)) ∈ F :=
      hw (p n) ((hm (Nat.zero_le n) : run x n ⊆ run x 0) (hp n))
    have stable (k n : ℕ) (hkn : k + 1 ≤ n) :
        p n k = e x k ∧ w (p n) k = v x k := by
      have hh : p n ∈ run x (k + 1) :=
        (hm hkn : run x n ⊆ run x (k + 1)) (hp n)
      rw [hs x k] at hh
      exact ⟨hh.1.2, hh.2⟩
    have hu : Tendsto p atTop (𝓝 (e x)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => (stable k n hn).1
    have hv : Tendsto (fun n => w (p n)) atTop (𝓝 (v x)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      exact tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn => (stable k n hn).2
    have hlim : Tendsto (fun n => (p n, w (p n))) atTop (𝓝 (e x, v x)) :=
      hu.prodMk_nhds hv
    exact ⟨v x, hF.mem_of_tendsto hlim (Eventually.of_forall mem)⟩

end FRONTIER10C.BorelCH
