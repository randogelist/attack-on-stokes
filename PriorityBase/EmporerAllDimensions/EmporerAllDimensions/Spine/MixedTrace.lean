import EmporerAllDimensions.Spine.MixedPrefix
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
Integer traces of the Fourier–sinc expansion. Sampling at y = r selects
the residual column n = r. All integer cell centres with the same periodic
frequency then contribute to a single Fourier coefficient. For the central
cell alone this yields exact interpolation of arbitrary square-summable data.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedTrace

open Filter
open scoped BigOperators Topology

variable {a b : ℕ}

def point (x : Residual a) (r : Lattice b) : Residual (a + b) :=
  Fin.append x (fun j => (r j : ℝ))

def periodicMode (a b : ℕ) (k : Lattice (a + b)) : Lattice a :=
  fun j => k (Fin.castAdd b j)

theorem periodicMode_append (p : Lattice a) (l : Lattice b) :
    periodicMode a b (Fin.append p l) = p :=
  funext fun j => Fin.append_left p l j

/-- Every nonperiodic integer frequency has phase one at an integer sample. -/
theorem character_sample (k : Lattice (a + b)) (x : Residual a) (r : Lattice b) :
    BX03.character k (point x r) = BX03.character (periodicMode a b k) x := by
  have hr (j : Fin b) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k (Fin.natAdd a j) : ℂ) *
        ((r j : ℝ) : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k (Fin.natAdd a j) : ℂ) *
        ((r j : ℝ) : ℂ) = ((k (Fin.natAdd a j) * r j : ℤ) : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  unfold BX03.character
  rw [Fin.sum_univ_add, Complex.exp_add]
  simp only [point, periodicMode, Fin.append_left, Fin.append_right, Complex.exp_sum,
    hr, Finset.prod_const_one, mul_one]

theorem wave_sample (k : Lattice (a + b)) (n : Lattice b) (x : Residual a) (r : Lattice b) :
    BX01.wave (a := a) (b := b) k n (point x r) =
      if r = n then BX03.character (periodicMode a b k) x else 0 := by
  have hy : (fun j : Fin b => point x r (Fin.natAdd a j)) = fun j => (r j : ℝ) :=
    funext fun j => Fin.append_right x (fun i => (r i : ℝ)) j
  change BX03.character k (point x r) *
    (BX01.packet n (fun j => point x r (Fin.natAdd a j)) : ℂ) = _
  rw [character_sample, hy, BX01.packet_sample]
  by_cases h : r = n <;> simp [h]

/-- Column selection is valid for any representation, with no decay assumption. -/
theorem sample {A : Coeff a b} {u : Lift a b} (hu : Represents a b A u)
    (x : Residual a) (r : Lattice b) (i : Fin (a + b)) :
    HasSum (fun k : Lattice (a + b) => A i k r * BX03.character (periodicMode a b k) x)
      ((u (point x r) i : ℝ) : ℂ) := by
  apply (hu (point x r) i).prod_fiberwise
  intro k
  apply (hasSum_ite_eq' r (A i k r * BX03.character (periodicMode a b k) x)).congr_fun
  intro n
  change A i k n * BX01.wave (a := a) (b := b) k n (point x r) =
    if r = n then A i k r * BX03.character (periodicMode a b k) x else 0
  rw [wave_sample]
  by_cases h : r = n <;> simp [h]

theorem column {A : Coeff a b} {u : Lift a b} (hu : Represents a b A u)
    (r : Lattice b) (i : Fin (a + b)) :
    HasSum (fun k => A i k r) ((u (point (0 : Residual a) r) i : ℝ) : ℂ) := by
  simpa [BX03.character] using sample hu 0 r i

def aliasCoeff (A : Coeff a b) (r : Lattice b) (i : Fin (a + b)) (p : Lattice a) : ℂ :=
  ∑' l : Lattice b, A i (Fin.append p l) r

theorem alias_summable {A : Coeff a b} {u : Lift a b} (hu : Represents a b A u)
    (r : Lattice b) (i : Fin (a + b)) (p : Lattice a) :
    Summable (fun l : Lattice b => A i (Fin.append p l) r) :=
  ((BX01.join a b).summable_iff.mpr (column hu r i).summable).prod_factor p

/-- Regroup the trace as a Fourier series over only the periodic modes. -/
theorem alias_series {A : Coeff a b} {u : Lift a b} (hu : Represents a b A u)
    (x : Residual a) (r : Lattice b) (i : Fin (a + b)) :
    HasSum (fun p : Lattice a => aliasCoeff A r i p * BX03.character p x)
      ((u (point x r) i : ℝ) : ℂ) := by
  apply ((BX01.join a b).hasSum_iff.mpr (sample hu x r i)).prod_fiberwise
  intro p
  apply ((alias_summable hu r i p).hasSum.mul_right (BX03.character p x)).congr_fun
  intro l
  change A i (Fin.append p l) r * BX03.character (periodicMode a b (Fin.append p l)) x =
    A i (Fin.append p l) r * BX03.character p x
  rw [periodicMode_append]

/-- One finite set of pairs controls all integer traces and all components. -/
theorem trace_tails (A : Coeff a b) (q : ℕ) (hq : a + b < 2 * q)
    (hl : Summable (levelTerm A q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (PairIndex a b), ∀ (T : Finset (Lattice (a + b))) (r : Lattice b),
      (∀ k ∈ T, (k,r) ∉ S) → ∀ (x : Residual a) (i : Fin (a + b)),
      ∑ k ∈ T, ‖A i k r * BX03.character (periodicMode a b k) x‖ < ε := by
  obtain ⟨S,hS⟩ := MixedSynthesis.uniform_tails A q hq hl hε
  refine ⟨S, fun T r hT x i => ?_⟩
  let e : Lattice (a + b) ↪ PairIndex a b :=
    ⟨fun k => (k,r), fun _ _ h => congrArg Prod.fst h⟩
  have hd : Disjoint S (T.map e) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp ht
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp ht
    exact hT k hk hp
  have h := hS (T.map e) hd (point x r) i
  rw [Finset.sum_map] at h
  change (∑ k ∈ T, ‖A i k r * BX01.wave (a := a) (b := b) k r (point x r)‖) < ε at h
  simpa [wave_sample] using h

/-- The sampled traces vanish at infinity uniformly in x and in the component. -/
theorem trace_vanishes {A : Coeff a b} {u : Lift a b} (hu : Represents a b A u)
    (q : ℕ) (hq : a + b < 2 * q) (hl : Summable (levelTerm A q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Finset (Lattice b), ∀ r ∉ R, ∀ (x : Residual a) (i : Fin (a + b)),
      ‖u (point x r) i‖ < ε := by
  classical
  obtain ⟨S,hS⟩ := trace_tails A q hq hl (half_pos hε)
  refine ⟨S.image Prod.snd, fun r hr x i => ?_⟩
  have ht : Tendsto (fun T : Finset (Lattice (a + b)) =>
      ∑ k ∈ T, A i k r * BX03.character (periodicMode a b k) x)
      atTop (𝓝 ((u (point x r) i : ℝ) : ℂ)) := sample hu x r i
  rw [← Complex.norm_real]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ht.norm
  refine Filter.Eventually.of_forall fun T => ?_
  have hd (k : Lattice (a + b)) (_ : k ∈ T) (hk : (k,r) ∈ S) : False :=
    hr (Finset.mem_image_of_mem Prod.snd hk)
  exact (norm_sum_le T (fun k => A i k r * BX03.character (periodicMode a b k) x)).trans
    (hS T r hd x i).le

/-- (R1) and (R2) suffice for a real representative, the alias formula and uniform decay. -/
theorem trace_realization (A : Coeff a b) (hl : AllLevels A) (hr : Hermitian A) :
    ∃! u : Lift a b, Represents a b A u ∧
      (∀ (r : Lattice b) (i : Fin (a + b)) (p : Lattice a),
        Summable (fun l : Lattice b => A i (Fin.append p l) r)) ∧
      (∀ (x : Residual a) (r : Lattice b) (i : Fin (a + b)),
        HasSum (fun p : Lattice a => aliasCoeff A r i p * BX03.character p x)
          ((u (point x r) i : ℝ) : ℂ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : Finset (Lattice b), ∀ r ∉ R,
        ∀ (x : Residual a) (i : Fin (a + b)), ‖u (point x r) i‖ < ε := by
  obtain ⟨u,⟨hu,_⟩,_⟩ := MixedSynthesis.representative A hl hr
  let q := (a + b) / 2 + 1
  have hq : a + b < 2 * q := by unfold q; omega
  exact ⟨u, ⟨hu, alias_summable hu, alias_series hu,
    fun _ hε => trace_vanishes hu q hq (hl q) hε⟩, fun _ hv => representative_unique A hv.1 hu⟩

/-- Only the central frequency cell is populated. No divergence constraint is imposed. -/
def central (a : ℕ) (s : Lattice b → Residual (a + b)) : Coeff a b :=
  fun i k n => if k = 0 then (s n i : ℂ) else 0

private def centralPair (a b : ℕ) (n : Lattice b) : PairIndex a b := (0, n)

private theorem centralPair_inj (a b : ℕ) : Function.Injective (centralPair a b) :=
  fun _ _ h => congrArg Prod.snd h

private theorem off_central (a : ℕ) (k : Lattice (a + b)) (n : Lattice b)
    (h : (k,n) ∉ Set.range (centralPair a b)) : k ≠ 0 := by
  rintro rfl
  exact h ⟨n, rfl⟩

theorem central_levels (a : ℕ) (s : Lattice b → Residual (a + b))
    (hs : ∀ i, Summable (fun n => ‖s n i‖ ^ 2)) : AllLevels (central a s) := by
  intro m
  apply (MixedEnergy.level_iff_parts (central a s) m).mpr
  intro i
  have hz : ∀ p ∉ Set.range (centralPair a b),
      MixedEnergy.part a b m (central a s i) p = 0 := by
    rintro ⟨k,n⟩ h
    simp [MixedEnergy.part, central, off_central a k n h]
  apply ((centralPair_inj a b).summable_iff hz).mp
  simpa [Function.comp_def, centralPair, MixedEnergy.part, central, weightSq,
    Complex.norm_real, Real.norm_eq_abs] using hs i

theorem central_hermitian (a : ℕ) (s : Lattice b → Residual (a + b)) :
    Hermitian (central a s) := by
  intro i k n
  by_cases h : k = 0 <;> simp [central, h]

theorem sinc_series (a : ℕ) (s : Lattice b → Residual (a + b)) {u : Lift a b}
    (hu : Represents a b (central a s) u) (x : Residual a) (y : Residual b) (i : Fin (a + b)) :
    HasSum (fun n : Lattice b => (s n i : ℂ) * (BX01.packet n y : ℂ))
      ((u (Fin.append x y) i : ℝ) : ℂ) := by
  let f := MixedReality.term a b (central a s) (Fin.append x y) i
  have hz : ∀ p ∉ Set.range (centralPair a b), f p = 0 := by
    rintro ⟨k,n⟩ h
    simp [f, MixedReality.term, central, off_central a k n h]
  have h : HasSum f ((u (Fin.append x y) i : ℝ) : ℂ) := hu (Fin.append x y) i
  apply (((centralPair_inj a b).hasSum_iff hz).mpr h).congr_fun
  intro n
  simp [Function.comp_def, f, MixedReality.term, centralPair, central, BX01.wave]

/-- Cardinal interpolation for any real square-summable sample vector on ℤᵇ. -/
theorem interpolation (a : ℕ) (s : Lattice b → Residual (a + b))
    (hs : ∀ i, Summable (fun n => ‖s n i‖ ^ 2)) :
    ∃! u : Lift a b, Represents a b (central a s) u ∧
      (∀ (x : Residual a) (y : Residual b) (i : Fin (a + b)),
        HasSum (fun n : Lattice b => (s n i : ℂ) * (BX01.packet n y : ℂ))
          ((u (Fin.append x y) i : ℝ) : ℂ)) ∧
      ∀ (x : Residual a) (r : Lattice b), u (point x r) = s r := by
  obtain ⟨u,⟨hu,_⟩,_⟩ := MixedSynthesis.representative (central a s)
    (central_levels a s hs) (central_hermitian a s)
  refine ⟨u, ⟨hu, sinc_series a s hu, ?_⟩, fun _ hv => representative_unique _ hv.1 hu⟩
  intro x r
  funext i
  apply Complex.ofReal_injective
  apply (sinc_series a s hu x (fun j => (r j : ℝ)) i).unique
  apply (hasSum_ite_eq' r (s r i : ℂ)).congr_fun
  intro n
  rw [BX01.packet_sample]
  by_cases h : r = n <;> simp [h]

end EmporerAllDimensions.MixedTrace
end
