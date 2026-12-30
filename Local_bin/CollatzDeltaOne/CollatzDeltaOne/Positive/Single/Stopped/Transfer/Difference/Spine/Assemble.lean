import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Segment
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Growth

/-!
Each block occupies a disjoint interval of binary exponents. Record its
excess over the prescribed low part as a residue
modulo 3^q. The difference witnesses make every individual residue set
a difference basis. The growth lemma selects one residue per block, and
Segment.join realizes the selected sum by one descending schedule.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def blockResidues (M H m q : ℕ) (target : ℕ → ℤ) (i : ℕ) :
    Finset (ZMod (3^q)) :=
  univ.filter fun c => ∃ a z : ℤ,
    (z : ZMod (3^q)) = c ∧
    Segment (i*M) M ((99-i)*H) ((100-i)*H) a ∧
    a ≡ target i + (3:ℤ)^m*z [ZMOD (3:ℤ)^(m+q)]

private theorem block_differences {M H m q i : ℕ} (target : ℕ → ℤ)
    (h : ∀ z : ℤ, ∃ a b : ℤ,
      Segment (i*M) M ((99-i)*H) ((100-i)*H) a ∧
      Segment (i*M) M ((99-i)*H) ((100-i)*H) b ∧
      a ≡ target i [ZMOD (3:ℤ)^m] ∧
      a-b ≡ (3:ℤ)^m*z [ZMOD (3:ℤ)^(m+q)]) (x : ZMod (3^q)) :
    ∃ c ∈ blockResidues M H m q target i,
      ∃ d ∈ blockResidues M H m q target i, c-d = x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨a,b,ha,hb,hl,hd⟩ := h z
  obtain ⟨u,hu⟩ := Int.modEq_iff_add_fac.mp hl.symm
  have h₁ : a ≡ target i + (3:ℤ)^m*u [ZMOD (3:ℤ)^(m+q)] := by
    rw [hu]
  have h₂ : b ≡ target i + (3:ℤ)^m*(u-z) [ZMOD (3:ℤ)^(m+q)] := by
    have hh := h₁.sub hd
    rw [sub_sub_cancel] at hh
    rw [show target i + (3:ℤ)^m*(u-z) = target i + (3:ℤ)^m*u - (3:ℤ)^m*z by ring]
    exact hh
  refine ⟨(u : ZMod (3^q)), ?_, ((u-z : ℤ) : ZMod (3^q)), ?_, ?_⟩
  · unfold blockResidues
    exact mem_filter.mpr ⟨mem_univ _,a,u,rfl,ha,h₁⟩
  · unfold blockResidues
    exact mem_filter.mpr ⟨mem_univ _,b,u-z,rfl,hb,h₂⟩
  · rw [Int.cast_sub,sub_sub_cancel]

private theorem join_residues {M H m q : ℕ} (target : ℕ → ℤ) (f : ℕ → ZMod (3^q))
    (hf : ∀ i < 100, f i ∈ blockResidues M H m q target i)
    (n : ℕ) (hn : n ≤ 100) :
    ∃ a z : ℤ, (z : ZMod (3^q)) = (∑ i ∈ range n, f i) ∧
      Segment 0 (n*M) ((100-n)*H) (100*H) a ∧
      a ≡ (∑ i ∈ range n, target i) + (3:ℤ)^m*z [ZMOD (3:ℤ)^(m+q)] := by
  induction n with
  | zero =>
    refine ⟨0,0,by simp,?_,by simp⟩
    rw [Nat.zero_mul]
    refine ⟨fun _ => 0, ?_, ?_, by simp⟩
    · intro i
      exact Fin.elim0 i
    · intro i j _
      exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨a,z,hz,ha,he⟩ := ih (by omega)
    have hmem := hf n (by omega)
    unfold blockResidues at hmem
    obtain ⟨b,u,hu,hb,hb'⟩ := (mem_filter.mp hmem).2
    refine ⟨a+b,z+u,?_,?_,?_⟩
    · rw [Int.cast_add,hz,hu,sum_range_succ]
    · have hseg : Segment (0+n*M) M ((99-n)*H) ((100-n)*H) b := by
        simpa only [Nat.zero_add] using hb
      rw [Nat.succ_mul,show 100-n.succ = 99-n by omega]
      exact Segment.join ha hseg (Nat.mul_le_mul_right H (by omega))
        (Nat.mul_le_mul_right H (by omega))
    · rw [sum_range_succ]
      have h := he.add hb'
      rw [show (∑ i ∈ range n, target i) + target n + (3:ℤ)^m*(z+u) =
        ((∑ i ∈ range n, target i) + (3:ℤ)^m*z) + (target n + (3:ℤ)^m*u) by ring]
      exact h

theorem assemble {M H m q : ℕ} (size : 3^q < (2:ℕ)^(2^50:ℕ)) (target : ℕ → ℤ)
    (blocks : ∀ i < 100, ∀ z : ℤ, ∃ a b : ℤ,
      Segment (i*M) M ((99-i)*H) ((100-i)*H) a ∧
      Segment (i*M) M ((99-i)*H) ((100-i)*H) b ∧
      a ≡ target i [ZMOD (3:ℤ)^m] ∧
      a-b ≡ (3:ℤ)^m*z [ZMOD (3:ℤ)^(m+q)]) :
    ∃ a : ℤ, Segment 0 (100*M) 0 (100*H) a ∧
      a ≡ (∑ i ∈ range 100, target i) [ZMOD (3:ℤ)^(m+q)] := by
  have hsize : Fintype.card (ZMod (3^q)) < (2:ℕ)^(2^50:ℕ) := by
    rw [ZMod.card]
    exact size
  obtain ⟨f,hf,hs⟩ := growth (blockResidues M H m q target)
    (fun i hi => block_differences target (blocks i hi)) hsize 0
  obtain ⟨a,z,hz,ha,he⟩ := join_residues target f hf 100 le_rfl
  have hd : (3:ℤ)^q ∣ z := by
    have hp := (ZMod.intCast_zmod_eq_zero_iff_dvd z (3^q)).mp (hz.trans hs)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hp
  have hzero : (3:ℤ)^m*z ≡ 0 [ZMOD (3:ℤ)^(m+q)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    rw [pow_add]
    exact mul_dvd_mul_left _ hd
  refine ⟨a,?_,he.trans ?_⟩
  · simpa only [Nat.sub_self,Nat.zero_mul] using ha
  · simpa only [add_zero] using hzero.add_left (∑ i ∈ range 100, target i)

end CollatzDeltaOne.Positive.Single.Steering
end
