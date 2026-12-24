import Spine.OrderedRootCapstone
import Mathlib.Topology.Order.MonotoneConvergence

/-! General d,q actual two-scale convergence receiver.
The physical random-cluster backend and volume comparison remain explicit
inputs. The already-compiled cubic Bernoulli slice is not used as a proof
of the real-q wired FK backend. -/
namespace IsingMatching
open Set Filter Topology

variable {theta : PercolationProbability} {W : FiniteObservable}

def VolumeAntitone (W : FiniteObservable) : Prop :=
  ∀ d q, Admissible d q → ∀ p ∈ Icc (0 : ℝ) 1,
    Antitone (fun n => W d q n p)

theorem DQ_ORDERED_LEVEL_ANTITONE : Antitone orderedLevel := by
  intro a b hab
  unfold orderedLevel
  apply one_div_le_one_div_of_le (by positivity)
  have he : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  linarith

theorem DQ_ROOT_BDDABOVE (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (hdq : Admissible d q) (j : ℕ) :
    BddAbove (range (fun n => orderedRoot W d q n j)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (B.root_mem d q hdq n j).2

theorem DQ_ROOT_MONOTONE_VOLUME (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (d : ℕ) (q : ℝ) (hdq : Admissible d q) (j : ℕ) :
    Monotone (fun n => orderedRoot W d q n j) := by
  intro a b hab
  have hb := B.root_mem d q hdq b j
  change orderedRoot W d q a j ≤ orderedRoot W d q b j
  apply ((B.root_crossing d q hdq a j _ hb)).mpr
  exact ((B.root_crossing d q hdq b j _ hb).mp le_rfl).trans
    (hV d q hdq _ hb hab)

theorem DQ_ROOT_ANTITONE_LEVEL (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (hdq : Admissible d q) (n : ℕ) :
    Antitone (fun j => orderedRoot W d q n j) := by
  intro a b hab
  have ha := B.root_mem d q hdq n a
  change orderedRoot W d q n b ≤ orderedRoot W d q n a
  apply ((B.root_crossing d q hdq n b _ ha)).mpr
  exact (DQ_ORDERED_LEVEL_ANTITONE hab).trans
    ((B.root_crossing d q hdq n a _ ha).mp le_rfl)

theorem DQ_VOLUME_ROOT_ANTITONE (B : OrderedBackend theta W)
    (d : ℕ) (q : ℝ) (hdq : Admissible d q) :
    Antitone (volumeRoot W d q) := by
  intro a b hab
  change (⨆ n, orderedRoot W d q n b) ≤ ⨆ n, orderedRoot W d q n a
  apply ciSup_le
  intro n
  exact (DQ_ROOT_ANTITONE_LEVEL B d q hdq n hab).trans
    (le_ciSup (DQ_ROOT_BDDABOVE B d q hdq a) n)

theorem DQ_VOLUME_TENDSTO (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) (d : ℕ) (q : ℝ) (hdq : Admissible d q) (j : ℕ) :
    Tendsto (fun n => orderedRoot W d q n j) atTop (𝓝 (volumeRoot W d q j)) :=
  tendsto_atTop_ciSup (DQ_ROOT_MONOTONE_VOLUME B hV d q hdq j)
    (DQ_ROOT_BDDABOVE B d q hdq j)

/-- Actual general two-scale convergence, once the explicit finite-volume
and infinite-volume hypotheses have been proved for the desired model. -/
theorem PC_DQ_ORDERED_CONVERGENCE (B : OrderedBackend theta W)
    (hV : VolumeAntitone W) :
    ∀ d q, Admissible d q →
      (∀ j, Tendsto (fun n => orderedRoot W d q n j)
        atTop (𝓝 (volumeRoot W d q j))) ∧
      Tendsto (volumeRoot W d q) atTop (𝓝 (p_c theta d q)) := by
  intro d q hdq
  refine ⟨DQ_VOLUME_TENDSTO B hV d q hdq, ?_⟩
  have hb : BddBelow (range (volumeRoot W d q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j,rfl⟩
    exact (volumeRoot_mem B d q hdq j).1
  have h := tendsto_atTop_ciInf (DQ_VOLUME_ROOT_ANTITONE B d q hdq) hb
  change Tendsto (volumeRoot W d q) atTop (𝓝 (OrderedSolution W d q)) at h
  rw [ORDERED_ROOT_IDENTIFICATION B d q hdq] at h
  exact h

end IsingMatching
