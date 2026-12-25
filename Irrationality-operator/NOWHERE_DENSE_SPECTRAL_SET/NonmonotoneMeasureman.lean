import NOWHERE_DENSE_SPECTRAL_SET.LiteratureLimitCX
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! B02: nonmonotone measurable carrier from summable successive
changes. The actual limit is eventual membership, not compact
intersection. No spectrality or existence assertion is used. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set Filter
open scoped ENNReal Topology

def GL_eventualCarrier {d : ℕ} (A : ℕ → Set (X d)) : Set (X d) :=
  ⋃ N : ℕ, ⋂ j : ℕ, A (N+j)

def GL_changeTail {d : ℕ} (A : ℕ → Set (X d)) (n : ℕ) : Set (X d) :=
  ⋃ j : ℕ, GL_change (A (n+j)) (A (n+j+1))

theorem NDS_GL_eventualCarrier_measurable {d : ℕ} (A : ℕ → Set (X d))
    (hm : ∀ n, MeasurableSet (A n)) : MeasurableSet (GL_eventualCarrier A) :=
  MeasurableSet.iUnion (fun N => MeasurableSet.iInter (fun j => hm (N+j)))

theorem NDS_GL_stable_outside_tail {d : ℕ} (A : ℕ → Set (X d)) (n : ℕ)
    (x : X d) (hx : x ∉ GL_changeTail A n) (j : ℕ) :
    x ∈ A (n+j) ↔ x ∈ A n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : x ∉ GL_change (A (n+j)) (A (n+j+1)) :=
      fun h => hx (mem_iUnion.mpr ⟨j,h⟩)
    have hEq : x ∈ A (n+j+1) ↔ x ∈ A (n+j) := by
      simp only [GL_change,mem_union,mem_diff,not_or] at hstep
      tauto
    exact hEq.trans ih

theorem NDS_GL_eventualCarrier_iff_of_no_change {d : ℕ}
    (A : ℕ → Set (X d)) (n : ℕ) (x : X d)
    (hx : x ∉ GL_changeTail A n) :
    x ∈ GL_eventualCarrier A ↔ x ∈ A n := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := mem_iUnion.mp h
    have hh := mem_iInter.mp hN n
    have hh' : x ∈ A (n+N) := by simpa [Nat.add_comm] using hh
    exact (NDS_GL_stable_outside_tail A n x hx N).mp hh'
  · intro h
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr
      (fun j => (NDS_GL_stable_outside_tail A n x hx j).mpr h)⟩

theorem NDS_GL_change_limit_subset_tail {d : ℕ}
    (A : ℕ → Set (X d)) (n : ℕ) :
    GL_change (A n) (GL_eventualCarrier A) ⊆ GL_changeTail A n := by
  intro x hx
  by_contra hn
  have he := NDS_GL_eventualCarrier_iff_of_no_change A n x hn
  simp only [GL_change,mem_union,mem_diff] at hx
  tauto

theorem NDS_GL_tail_volume_le {d : ℕ} (A : ℕ → Set (X d))
    (e : ℕ → ℝ≥0∞)
    (hc : ∀ n, volume (GL_change (A n) (A (n+1))) ≤ e n) (n : ℕ) :
    volume (GL_changeTail A n) ≤ ∑' j, e (j+n) := by
  calc
    _ ≤ ∑' j, volume (GL_change (A (n+j)) (A (n+j+1))) :=
      measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum (fun j => by simpa [Nat.add_comm j n] using hc (n+j))

theorem NDS_GL_change_limit_tendsto {d : ℕ} (A : ℕ → Set (X d))
    (e : ℕ → ℝ≥0∞)
    (hc : ∀ n, volume (GL_change (A n) (A (n+1))) ≤ e n)
    (hs : ∑' n, e n ≠ ⊤) :
    Tendsto (fun n => volume (GL_change (A n) (GL_eventualCarrier A)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (ENNReal.tendsto_sum_nat_add e hs) (fun _ => bot_le) ?_
  intro n
  exact (measure_mono (NDS_GL_change_limit_subset_tail A n)).trans
    (NDS_GL_tail_volume_le A e hc n)

theorem NDS_GL_eventualCarrier_pos {d : ℕ} (A : ℕ → Set (X d))
    (e : ℕ → ℝ≥0∞)
    (hc : ∀ n, volume (GL_change (A n) (A (n+1))) ≤ e n)
    (hs : ∑' n, e n ≠ ⊤) (c : ℝ≥0∞) (hp : 0 < c)
    (mass : ∀ n, c ≤ volume (A n)) :
    0 < volume (GL_eventualCarrier A) := by
  by_contra! h
  have hz : volume (GL_eventualCarrier A) = 0 := le_antisymm h bot_le
  have hsub (n : ℕ) : A n ⊆ GL_eventualCarrier A ∪ GL_changeTail A n := by
    intro x hx
    by_cases hB : x ∈ GL_eventualCarrier A
    · exact Or.inl hB
    · exact Or.inr (NDS_GL_change_limit_subset_tail A n (Or.inl ⟨hx,hB⟩))
  have htail (n : ℕ) : c ≤ ∑' j, e (j+n) := by
    calc
      _ ≤ volume (A n) := mass n
      _ ≤ volume (GL_eventualCarrier A ∪ GL_changeTail A n) := measure_mono (hsub n)
      _ ≤ volume (GL_eventualCarrier A) + volume (GL_changeTail A n) := measure_union_le _ _
      _ ≤ _ := by rw [hz,zero_add]; exact NDS_GL_tail_volume_le A e hc n
  have hev := (ENNReal.tendsto_sum_nat_add e hs).eventually (eventually_lt_nhds hp)
  obtain ⟨n,hn⟩ := hev.exists
  exact (not_lt_of_ge (htail n)) hn

theorem NDS_GL_eventualCarrier_subset {d : ℕ} (A : ℕ → Set (X d)) {Q : Set (X d)}
    (hQ : ∀ n, A n ⊆ Q) : GL_eventualCarrier A ⊆ Q := by
  intro x hx
  obtain ⟨N,hN⟩ := mem_iUnion.mp hx
  exact hQ (N+0) (mem_iInter.mp hN 0)

/-- Receiver at set level: persistent open holes yield nowhere density
of the eventual carrier even when that carrier is not closed. -/
theorem NDS_GL_eventualCarrier_nowhereDense {d : ℕ} (A : ℕ → Set (X d))
    (holes : ∀ U : Set (X d), IsOpen U → U.Nonempty →
      ∃ V : Set (X d), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
        ∃ N : ℕ, ∀ n, N ≤ n → Disjoint V (A n)) :
    IsNowhereDense (GL_eventualCarrier A) := by
  unfold IsNowhereDense
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨V,hVo,⟨y,hy⟩,hsub,N,hN⟩ :=
    holes _ isOpen_interior ⟨x,hx⟩
  have hDis : Disjoint V (GL_eventualCarrier A) := by
    apply disjoint_left.mpr
    intro z hz hA
    obtain ⟨M,hM⟩ := mem_iUnion.mp hA
    exact (disjoint_left.mp (hN (M+N) (Nat.le_add_left _ _))) hz (mem_iInter.mp hM N)
  have hycl : y ∈ closure (GL_eventualCarrier A) :=
    interior_subset (hsub hy)
  have := mem_closure_iff_nhds.mp hycl V (hVo.mem_nhds hy)
  obtain ⟨z,hzA,hzV⟩ := this
  exact (disjoint_left.mp hDis) hzV hzA

#print axioms NDS_GL_eventualCarrier_measurable
#print axioms NDS_GL_change_limit_subset_tail
#print axioms NDS_GL_change_limit_tendsto
#print axioms NDS_GL_eventualCarrier_pos
#print axioms NDS_GL_eventualCarrier_nowhereDense

end NowhereDenseSpectralNative
