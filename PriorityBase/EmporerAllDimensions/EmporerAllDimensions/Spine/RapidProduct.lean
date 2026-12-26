import EmporerAllDimensions.Spine.RealSlots
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Module.Equiv

/-! Finite interleaving and extraction preserve the original rapid topology.
There is no loss of moment order in either direction. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.RapidProduct

open AttackOnStokes.Bridges.DomainFrechetIsomorphism RealSlots Filter
open scoped BigOperators Topology

variable {d : ℕ} [NeZero d]

private def pos (i : Fin d) (n : ℕ) := (Nat.divModEquiv d).symm (n,i)

private theorem compare (m : ℕ) (i : Fin d) (n : ℕ) :
    rapidWeight m n ≤ rapidWeight m (pos i n) ∧
    rapidWeight m (pos i n) ≤ (d : ℝ)^m * rapidWeight m n := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hlo : 1 + n ≤ 1 + pos i n := by
    change 1 + n ≤ 1 + (n * d + i.val)
    have h : n ≤ n*d := le_mul_of_one_le_right (Nat.zero_le _) hd
    omega
  have hhi : 1 + pos i n ≤ d * (1+n) := by
    change 1 + (n*d + i.val) ≤ d * (1+n)
    rw [mul_add, mul_one, mul_comm d n]
    omega
  unfold rapidWeight
  rw [← mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) (by exact_mod_cast hlo) _,
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hhi) _⟩

def take (b : rapidSpace) (i : Fin d) (n : ℕ) : ℝ := b.val (pos i n)

theorem take_bounds (b : rapidSpace) (m : ℕ) (i : Fin d) :
    Summable (fun n => rapidWeight m n * ‖take b i n‖) ∧
    rapidMass m (take b i) ≤ rapidMass m b.val := by
  have hi : Function.Injective (pos i) := fun _ _ h =>
    congrArg Prod.fst ((Nat.divModEquiv d).symm.injective h)
  exact subseries (f := fun n => rapidWeight m n * ‖take b i n‖)
    (g := fun n => rapidWeight m n * ‖b.val n‖) (pos i) hi
    (fun _ => by unfold rapidWeight; positivity) (fun _ => by unfold rapidWeight; positivity)
    (fun n => mul_le_mul_of_nonneg_right (compare m i n).1 (norm_nonneg _)) (b.property m)

def weave (v : Fin d → rapidSpace) (k : ℕ) : ℝ :=
  (v ((Nat.divModEquiv d k).2)).val (Nat.divModEquiv d k).1

theorem weave_pos (v : Fin d → rapidSpace) (i : Fin d) (n : ℕ) :
    weave v (pos i n) = (v i).val n := by simp only [weave, pos, Equiv.apply_symm_apply]

theorem weave_bounds (v : Fin d → rapidSpace) (m : ℕ) :
    Summable (fun n => rapidWeight m n * ‖weave v n‖) ∧
    rapidMass m (weave v) ≤ (d : ℝ)^m * ∑ i, rapidMass m (v i).val := by
  let G := fun p : ℕ × Fin d => rapidWeight m p.1 * ‖(v p.2).val p.1‖
  have hn (p) : 0 ≤ G p := by unfold G rapidWeight; positivity
  have ht : HasSum (fun n => ∑ i, G (n,i)) (∑ i, rapidMass m (v i).val) :=
    hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      (show Summable (fun n => rapidWeight m n * ‖(v i).val n‖) from (v i).property m).hasSum)
  have hs : Summable G := by
    refine (summable_prod_of_nonneg (f := G) hn).mpr ⟨fun _ => Summable.of_finite, ?_⟩
    simpa only [tsum_fintype] using ht.summable
  have he : ∑' p, G p = ∑ i, rapidMass m (v i).val := by
    rw [hs.tsum_prod]
    simpa only [tsum_fintype] using ht.tsum_eq
  have hle (k : ℕ) : rapidWeight m k * ‖weave v k‖ ≤ (d : ℝ)^m * G (Nat.divModEquiv d k) := by
    obtain ⟨⟨n,i⟩,rfl⟩ := (Nat.divModEquiv d).symm.surjective k
    rw [Equiv.apply_symm_apply]
    change rapidWeight m (pos i n) * ‖weave v (pos i n)‖ ≤
      (d : ℝ)^m * (rapidWeight m n * ‖(v i).val n‖)
    rw [weave_pos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (compare m i n).2 (norm_nonneg _)
  obtain ⟨h1,h2⟩ := subseries (f := fun n => rapidWeight m n * ‖weave v n‖)
    (g := fun p => (d : ℝ)^m * G p) (Nat.divModEquiv d) (Nat.divModEquiv d).injective
    (fun _ => by unfold rapidWeight; positivity) (fun p => mul_nonneg (by positivity) (hn p))
    hle (hs.mul_left _)
  rw [tsum_mul_left, he] at h2
  exact ⟨h1,h2⟩

def interleave (d : ℕ) [NeZero d] : (Fin d → rapidSpace) ≃ₗ[ℝ] rapidSpace where
  toFun v := ⟨weave v, fun m => (weave_bounds v m).1⟩
  invFun b i := ⟨take b i, fun m => (take_bounds b m i).1⟩
  left_inv v := by
    funext i
    exact Subtype.ext (funext fun n => weave_pos v i n)
  right_inv b := by
    apply Subtype.ext
    funext n
    exact congrArg b.val ((Nat.divModEquiv d).symm_apply_apply n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def equiv (d : ℕ) [NeZero d] :
    letI : TopologicalSpace rapidSpace := rapidTopology
    (Fin d → rapidSpace) ≃L[ℝ] rapidSpace := by
  letI : TopologicalSpace rapidSpace := rapidTopology
  refine { interleave d with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply continuous_iff_continuousAt.mpr
    intro b
    apply (tendsto_rapid (𝓝 b) (interleave d) (interleave d b)).mpr
    intro m
    have hh (i : Fin d) := (tendsto_rapid (𝓝 b) (fun x => x i) (b i)).mp
      (continuous_apply i |>.tendsto b) m
    have ht : Tendsto (fun x : Fin d → rapidSpace => ∑ i, rapidMass m ((x-b) i).val)
        (𝓝 b) (𝓝 0) := by
      simpa only [Finset.sum_const_zero, Pi.sub_apply] using
        tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hh i)
    have hc := ht.const_mul ((d : ℝ) ^ m)
    rw [mul_zero] at hc
    refine squeeze_zero ?_ ?_ hc
    · intro x
      exact (norm_nonneg _).trans_eq (norm_rapidLevel _ _)
    · intro x
      rw [← map_sub]
      exact (weave_bounds (x-b) m).2
  · apply continuous_iff_continuousAt.mpr
    intro b
    change Tendsto (interleave d).symm (𝓝 b) (𝓝 ((interleave d).symm b))
    rw [tendsto_pi_nhds]
    intro i
    apply (tendsto_rapid (𝓝 b) (fun x => (interleave d).symm x i)
      ((interleave d).symm b i)).mpr
    intro m
    have ht := (tendsto_rapid (𝓝 b) id b).mp tendsto_id m
    refine squeeze_zero ?_ ?_ ht
    · intro x
      exact (norm_nonneg _).trans_eq (norm_rapidLevel _ _)
    · intro x
      rw [← Pi.sub_apply, ← map_sub]
      exact (take_bounds (x-b) m i).2

end EmporerAllDimensions.RapidProduct
end
