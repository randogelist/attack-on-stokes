import Layers
import Transport
import RampsCheck
import Partition

/-!
The geometric construction is isolated from the arithmetic verification.
Only strictly positive, contiguous, nonempty targets require a design.
-/
noncomputable section
namespace Peng.Cert
open Finset Function OMA.S_arxiv_2606_27606

def TransportDesigns : Prop :=
  ∀ (M : ℕ) (Z : ℕ → ℝ), 0 < M → (∀ i < M, 0 < Z i) →
    ∃ (ι : Type) (s : Finset ι),
      Nonempty (Ramps.Design s M 3073 Z (fun i => Ramps.Concrete.G i) 639999998868932)

lemma center_support {V : ℤ → ℝ} (hf : HasFiniteSupport V)
    (hn : ∀ i, 0 ≤ V i) (ha : Antitone (V ∘ centerSite)) :
    ∃ (l : ℤ) (M : ℕ), support V ⊆ ↑(interval l M) ∧ ∀ i < M, 0 < vec V l i := by
  classical
  have hex : ∃ n : ℕ, V (centerSite n) = 0 := by
    obtain ⟨i,hi⟩ := Set.Finite.exists_notMem hf
    exact ⟨centerRank i,by rw [centerSite_rank];simpa [mem_support] using hi⟩
  let M := Nat.find hex
  have hif (i : ℤ) : i ∈ support V ↔ centerRank i < M := by
    constructor
    · intro hi
      by_contra! h
      have hh := ha h
      simp only [comp_apply, centerSite_rank] at hh
      have hz : V (centerSite M) = 0 := Nat.find_spec hex
      exact hi (le_antisymm (hh.trans_eq hz) (hn i))
    · intro hi hz
      have he : V (centerSite (centerRank i)) = 0 := by rw [centerSite_rank];exact hz
      exact not_le_of_gt hi (Nat.find_min' hex he)
  let l := -(((M-1)/2 : ℕ) : ℤ)
  have he (i : ℤ) : i ∈ support V ↔ i ∈ interval l M := by
    rw [hif,interval_mem]
    unfold centerRank l
    split <;> omega
  refine ⟨l,M,fun i hi => (he i).mp hi, ?_⟩
  intro i hi
  exact lt_of_le_of_ne (hn _) ((mem_support.mp ((he (l+i)).mpr
    (interval_mem.mpr (by omega)))).symm)

lemma transport_young (designs : TransportDesigns) : PositiveYoung := by
  intro Z hZ hn S hs
  obtain ⟨V,hV,hv,horder,hdec,_,hm,h0,hcmp⟩ := exists_rearrangement hZ hn
  obtain ⟨l,M,hsub,hpos⟩ := center_support hV hv horder
  rw [hm, ← vec_mass hsub]
  refine (autocorr_positive_cube_le hn hv h0 hcmp S hs).trans
    ((vec_prefix_le hsub hv S.card).trans ?_)
  rcases Nat.eq_zero_or_pos M with rfl|hp
  · simp [Ramps.normMass]
  obtain ⟨ι,s,⟨d⟩⟩ := designs M (vec V l) hp hpos
  refine Ramps.Concrete.shifts d (fun i => hv _) ?_
  intro n _
  rw [vec_corr hsub,vec_corr hsub]
  exact hdec (Nat.le_succ n)

theorem bound_of_designs (cells : AllCells) (designs : TransportDesigns)
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (cut : ∀ i, N < i → x i = 0) :
    C N x ≤ (2002927 / 1000000) * A N x * E3 N x :=
  bound_of_cells cells (transport_young designs) N x hx cut

end Peng.Cert
