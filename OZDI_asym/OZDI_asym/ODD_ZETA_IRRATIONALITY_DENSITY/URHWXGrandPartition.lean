import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandSites
import Mathlib.Tactic.Choose

/-!
# A simultaneous multiset partition from compact convergence

For each fixed outer radius, remove the open isolating disks from the
closed outer disk. The compact remainder is free of completion zeros,
so eventually it contains no polynomial root. Count roots in the closed
isolating disks and put everything else in the tail.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter Metric
open scoped Topology Classical

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}

namespace Disk

def leftover (s : Finset D.Root) (r : D.Root → ℝ) (t : Multiset ℂ) : Multiset ℂ :=
  t.filter (fun w => ¬ ∃ i ∈ s, ‖w-i.val‖ ≤ r i)

theorem partition (s : Finset D.Root) (r : D.Root → ℝ)
    (hsep : ∀ i j : D.Root, j ≠ i → 2*r i < dist j.val i.val) (t : Multiset ℂ) :
    t = (∑ i ∈ s, t.filter (fun w => ‖w-i.val‖ ≤ r i)) + leftover s r t := by
  apply Multiset.ext.mpr
  intro w
  unfold leftover
  rw [Multiset.count_add, Multiset.count_sum', Multiset.count_filter]
  by_cases hw : ∃ i ∈ s, ‖w-i.val‖ ≤ r i
  · rw [if_neg (not_not.mpr hw), add_zero]
    obtain ⟨i, hi, hwi⟩ := hw
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [Multiset.count_filter, if_pos hwi]
    intro j _ hj
    have hout : ¬ ‖w-j.val‖ ≤ r j := by
      intro hwj
      have h₁ := hsep i j hj
      have h₂ := hsep j i (Ne.symm hj)
      rw [dist_comm] at h₂
      have ht := dist_triangle j.val w i.val
      rw [dist_comm j.val w, dist_eq_norm w j.val, dist_eq_norm w i.val] at ht
      linarith
    rw [Multiset.count_filter, if_neg hout]
  · rw [if_pos hw, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [Multiset.count_filter, if_neg (fun h => hw ⟨i, hi, h⟩)]

end Disk

namespace Approximation

theorem leftover_outside (h : Approximation D E) {K : Set ℂ} (hK : IsCompact K)
    (s : Finset D.Root) (hs : ∀ i : D.Root, i.val ∈ K → i ∈ s)
    (r : D.Root → ℝ) (hr : ∀ i, 0 < r i) :
    ∀ᶠ X in atTop, ∀ w ∈ Disk.leftover s r (E.poly X).roots, w ∉ K := by
  let V := ⋃ i ∈ s, ball i.val (r i)
  have hopen : IsOpen V := isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball))
  have hc : IsCompact (K ∩ Vᶜ) := hK.inter_right hopen.isClosed_compl
  have hn : ∀ w ∈ K ∩ Vᶜ, D.H w ≠ 0 := by
    intro w hw he
    let i : D.Root := ⟨w, he⟩
    exact hw.2 (Set.mem_iUnion₂.mpr ⟨i, hs i hw.1, mem_ball_self (hr i)⟩)
  filter_upwards [Disk.nonvanishing hc D.entire.continuous.continuousOn hn (h.on_compact hc)]
    with X hx
  intro w hw hwK
  unfold Disk.leftover at hw
  obtain ⟨hp, hout⟩ := Multiset.mem_filter.mp hw
  have hv : w ∉ V := by
    intro hwV
    obtain ⟨i, hi, hwi⟩ := Set.mem_iUnion₂.mp hwV
    exact hout ⟨i, hi, mem_closedBall_iff_norm.mp (ball_subset_closedBall hwi)⟩
  exact hx w ⟨hwK, hv⟩ (Polynomial.isRoot_of_mem_roots hp).eq_zero

/-- Only compact convergence is used for the qualitative count. The
radius N is fixed before the eventual polynomial cutoff is chosen. -/
theorem clusters_exist (h : Approximation D E) (N : ℕ) : Nonempty (Clusters D E N) := by
  have hK := isCompact_closedBall (0 : ℂ) ((N : ℝ) + 3)
  obtain ⟨s, hs⟩ := D.finite_sites hK
  choose r b hh using h.at_site
  have hr : ∀ i, 0 < r i := fun i => (hh i).1
  have hsep : ∀ i j : D.Root, j ≠ i → 2*r i < dist j.val i.val := fun i => (hh i).2.1
  have hall : ∀ᶠ X in atTop, ∀ i ∈ s,
      (E.poly X).roots.filter (fun w => ‖w-i.val‖ ≤ r i) =
        (Finset.univ : Finset (Fin (D.mass i))).val.map (fun k => b i k X) :=
    (eventually_all_finset s).mpr (fun i _ => (hh i).2.2.2)
  refine ⟨{
    sites := s
    covers := fun i hi => hs i (Completion.in_outer_disk i N hi)
    root := b
    converges := fun i _ => (hh i).2.2.1
    rest := fun X => Disk.leftover s r (E.poly X).roots
    partition := ?_ }⟩
  filter_upwards [hall, h.leftover_outside hK s hs r hr] with X hx hout
  constructor
  · intro w hw
    have hn := hout w hw
    rw [mem_closedBall_iff_norm, sub_zero] at hn
    exact le_of_not_ge hn
  · exact (Disk.partition s r hsep (E.poly X).roots).trans
      (congrArg (fun t => t + Disk.leftover s r (E.poly X).roots) (Finset.sum_congr rfl hx))

end Approximation

def LocalEuler.clusters (h : LocalEuler D E) (N : ℕ) : Clusters D E N :=
  Classical.choice (h.germBound.approximation.clusters_exist N)

end Secondgen.Admission.OddURH.GrandReadout

end
