import EmporerAllDimensions.Spine.DomainReduction
import EmporerAllDimensions.Spine.MixedTrace

/-!
Downstream of MixedPrefix. Real rapid data are stored on a single ray of
integer samples in one periodic velocity component. This gives an injective
representation for every genuine mixed product. It makes no claim that the
image is all mixed fields, that the sinc lift is Schwartz, or that the
encoding commutes with the equations of motion.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.DomainPrefix

open AttackOnStokes.Bridges.D2_TORUS
open AttackOnStokes.Bridges.DomainFrechetIsomorphism
open DomainReduction MixedTrace
open scoped BigOperators

variable {a b d : ℕ}

def ray (b n : ℕ) : Lattice b := fun _ => (n : ℤ)

theorem ray_injective (b : ℕ) [NeZero b] : Function.Injective (ray b) := by
  intro m n h
  simpa [ray] using congrFun h (0 : Fin b)

def along (b : ℕ) (c : rapidSpace) : Lattice b → ℝ :=
  Function.extend (ray b) c.val 0

theorem along_ray (b : ℕ) [NeZero b] (c : rapidSpace) (n : ℕ) :
    along b c (ray b n) = c.val n :=
  (ray_injective b).extend_apply _ _ _

theorem along_zero (c : rapidSpace) (r : Lattice b) (h : r ∉ Set.range (ray b)) :
    along b c r = 0 := Function.extend_apply' _ _ _ h

theorem along_square (b : ℕ) [NeZero b] (c : rapidSpace) :
    Summable (fun r => ‖along b c r‖ ^ 2) := by
  have hs : Summable (fun n => ‖c.val n‖) := by
    simpa [rapidWeight] using (show Summable (fun n => rapidWeight 0 n * ‖c.val n‖) from
      c.property 0)
  have he : Summable (fun n => ‖c.val n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
      (hs.mul_left (∑' n, ‖c.val n‖))
    intro n
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hs.le_tsum n (fun j _ => norm_nonneg _)) (norm_nonneg _)
  have hz : ∀ r ∉ Set.range (ray b), ‖along b c r‖ ^ 2 = 0 :=
    fun r hr => by simp [along_zero c r hr]
  apply ((ray_injective b).summable_iff hz).mp
  change Summable (fun n : ℕ => ‖along b c (ray b n)‖ ^ 2)
  simpa only [along_ray] using he

def samples (b : ℕ) (j : Fin a) (c : rapidSpace) (r : Lattice b) : Residual (a+b) :=
  Fin.append (fun i => if i = j then along b c r else 0) (fun _ : Fin b => 0)

def array (b : ℕ) (j : Fin a) (c : rapidSpace) : Coeff a b :=
  central a (samples b j c)

theorem samples_square (b : ℕ) [NeZero b] (j : Fin a) (c : rapidSpace) (i : Fin (a+b)) :
    Summable (fun r => ‖samples b j c r i‖ ^ 2) := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · by_cases h : k = j
    · simpa [samples, Fin.append_left, h] using along_square b c
    · simp [samples, Fin.append_left, h]
  · simp [samples, Fin.append_right]

theorem admissible (b : ℕ) [NeZero b] (j : Fin a) (c : rapidSpace) :
    Admissible (array b j c) := by
  refine ⟨central_levels a _ (samples_square b j c), central_hermitian a _, ?_,
    fun h => (NeZero.ne b h).elim⟩
  intro k n
  apply Finset.sum_eq_zero
  intro i _
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · rw [X_left]
    by_cases h : k = 0 <;> simp [array, central, h]
  · rw [X_right]
    simp [array, central, samples, Fin.append_right]

def realize (b : ℕ) [NeZero b] (j : Fin a) (c : rapidSpace) : Lift a b :=
  (interpolation a (samples b j c) (samples_square b j c)).exists.choose

theorem represents (b : ℕ) [NeZero b] (j : Fin a) (c : rapidSpace) :
    Represents a b (array b j c) (realize b j c) :=
  (interpolation a (samples b j c) (samples_square b j c)).exists.choose_spec.1

theorem recover (b : ℕ) [NeZero b] (j : Fin a) (c : rapidSpace) (x : Residual a) (n : ℕ) :
    realize b j c (point x (ray b n)) (Fin.castAdd b j) = c.val n := by
  have h : realize b j c (point x (ray b n)) = samples b j c (ray b n) :=
    (interpolation a (samples b j c) (samples_square b j c)).exists.choose_spec.2.2 x _
  rw [h]
  simp [samples, Fin.append_left, along_ray]

theorem injective (b : ℕ) [NeZero b] (j : Fin a) : Function.Injective (realize b j) := by
  intro c e h
  apply Subtype.ext
  funext n
  rw [← recover b j c 0 n, ← recover b j e 0 n, h]

/-- Every periodic input has a faithful mixed realization. The discrete
sample sequence recovers all its independent Fourier coordinates. -/
theorem torus_to_mixed (d : ℕ) (hd : 2 ≤ d) (b : ℕ) [NeZero b] (j : Fin a) :
    letI : TopologicalSpace (physicalSpace d) := physicalTopology d
    letI : TopologicalSpace rapidSpace := rapidTopology
    ∃ T : physicalSpace d ≃L[ℝ] rapidSpace,
      Function.Injective (fun u => realize b j (T u)) ∧
      ∀ u, Admissible (array b j (T u)) ∧
        Represents a b (array b j (T u)) (realize b j (T u)) ∧
        ∀ x n, realize b j (T u) (point x (ray b n)) (Fin.castAdd b j) = (T u).val n := by
  letI : TopologicalSpace (physicalSpace d) := physicalTopology d
  letI : TopologicalSpace rapidSpace := rapidTopology
  let T := torusRapid d hd
  exact ⟨T, (injective b j).comp T.injective,
    fun u => ⟨admissible b j (T u), represents b j (T u), recover b j (T u)⟩⟩

#check MixedTrace.trace_realization
#check SchwartzCurl.mem_range_potentialMap_iff
#check SchwartzSplit.Slice.equiv
#check DomainReduction.periodic_sequence
#check DomainReduction.torusChange
#check DomainReduction.domain_iff_euclidean
#check DomainReduction.domain_of_scalar

end EmporerAllDimensions.DomainPrefix
end
