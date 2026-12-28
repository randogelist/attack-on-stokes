import RiemannWetzel.Spine.FreshBlock
import RiemannWetzel.Spine.LocalJetOrder

/-!
BX08 for all nodes and all cutoffs. The target orbit is treated once, using
the already scheduled derivatives. The remaining finitely many squared
coordinates are protected in a single real mask. No lower bound on spacing
of the ordinates or size of the jet response is needed.
-/
noncomputable section
namespace RiemannWetzel.Spectrum
open Set Polynomial
open scoped Classical ComplexConjugate Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {D : Spectrum} {b : Config}

namespace JetStep

/-- A nonzero real perturbation in the first parameter writes the response
as a real multiple of a difference of two symmetric curves. -/
theorem wave_even (hb : D.allowed univ b) (P : RootBlock) (slot : Fin P.size → ℕ)
    (hi : Function.Injective slot)
    (hbase : P.base = monicPart b (Finset.univ.image slot))
    (hroom : ∀ i, ∀ x ∈ Ioo (P.lo i) (P.hi i), D.canMove univ (slot i) (-x)) :
    RealEven (wave D b (Finset.univ.image slot) P.mask) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (bx07 P)
  obtain ⟨u, hu, hu'⟩ := exists_between hε
  have ht : dist ((u, 0) : ℝ × ℝ) 0 < ε := by
    change dist ((u, 0) : ℝ × ℝ) (0, 0) < ε
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hu]
    exact max_lt hu' hε
  obtain ⟨r, hr⟩ := hball ht
  obtain ⟨c, hc, _, _, he⟩ := replace_roots hb P slot hi hbase hroom hr
  let W := wave D b (Finset.univ.image slot) P.mask
  have h (s : ℂ) : W s * (u : ℂ) = D.curve c s - D.curve b s := by
    simpa only [W, wave, Pi.mul_apply, Complex.ofReal_zero, zero_mul, add_zero] using (he s).symm
  have h₁ := D.bx04_symmetry (allowed_box hb)
  have h₂ := D.bx04_symmetry (allowed_box hc)
  have hu₀ := Complex.ofReal_ne_zero.mpr hu.ne'
  change RealEven W
  constructor
  · intro s
    apply mul_right_cancel₀ hu₀
    rw [h, h, h₂.1, h₁.1]
  · intro s
    change W (conj s) = conj (W s)
    apply mul_right_cancel₀ hu₀
    have hh : conj (W s) * (u : ℂ) = conj (W s * (u : ℂ)) := by
      rw [_root_.map_mul, Complex.conj_ofReal]
    rw [hh, h, h, _root_.map_sub]
    exact congrArg₂ (fun x y : ℂ => x - y) (h₂.2 s) (h₁.2 s)

def orbit (s z : ℂ) : Prop := node s = node z ∨ node s = conj (node z)

theorem orbit_reverse {s z : ℂ} (h : orbit s z) : orbit z s := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, starRingEnd_self_apply])

def site (e : ℕ → ℂ) (j : ℕ) : ℂ := e (Nat.unpair j).1

def level (j : ℕ) : ℕ := (Nat.unpair j).2

def oldNodes (e : ℕ → ℂ) (n : ℕ) : Finset ℂ :=
  ((Finset.range n).image (fun j => node (site e j))).filter
    (fun y => node (site e n) ≠ y ∧ node (site e n) ≠ conj y)

def depth (n : ℕ) : ℕ := (Finset.range n).sup level + 1

/-- Repeated or symmetry-related nodes can already occur in the history.
If their order reached the target order, the current task would be Gaussian. -/
theorem old_in_orbit (hb : D.Box b) {e : ℕ → ℂ} {n j : ℕ}
    (hprev : ∀ i < n, Gaussian (jetAt D.curve e i b))
    (hnew : ¬ Gaussian (jetAt D.curve e n b))
    (hj : j < n) (ho : orbit (site e n) (site e j)) :
    level j < level n := by
  by_contra! hle
  apply hnew
  have hg : Gaussian (iteratedDeriv (level n) (D.curve b) (site e j)) := by
    rcases hle.eq_or_lt with h | h
    · rw [h]
      exact hprev j hj
    · exact jetAt_prior (φ := D.curve) (e := e) (n := j) (b := b)
        (fun i hi => hprev i (hi.trans hj)) (level n) h
  exact orbit_gaussian (D.bx04_entire hb) (D.bx04_symmetry hb)
    (s := site e n) (t := site e j) ho hg

theorem old_vanishing (hb : D.Box b) {e : ℕ → ℂ} {n : ℕ}
    (hprev : ∀ i < n, Gaussian (jetAt D.curve e i b))
    (hnew : ¬ Gaussian (jetAt D.curve e n b))
    (B : Finset ℕ) (V : ℝ[X])
    (hprotect : ∀ y ∈ oldNodes e n,
      ((X - C y) * (X - C (conj y))) ^ depth n ∣ V.map Complex.ofRealHom)
    (he : RealEven (wave D b B V))
    (hlow : ∀ i < level n, iteratedDeriv i (wave D b B V) (site e n) = 0)
    (j : ℕ) (hj : j < n) (i : ℕ) (hi : i ≤ level j) :
    iteratedDeriv i (wave D b B V) (site e j) = 0 := by
  by_cases ho : orbit (site e n) (site e j)
  · have hlt := old_in_orbit hb hprev hnew hj ho
    exact orbit_zero (wave_diff hb B V) he (s := site e j) (t := site e n)
      (orbit_reverse ho) (hlow i (hi.trans_lt hlt))
  · have hm : node (site e j) ∈ oldNodes e n := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
      · exact ⟨fun h => ho (Or.inl h), fun h => ho (Or.inr h)⟩
    have hjd : level j < depth n :=
      Nat.lt_succ_of_le (Finset.le_sup (f := level) (Finset.mem_range.mpr hj))
    exact protected_response hb B V (site e j) (depth n) (hprotect _ hm) i (hi.trans_lt hjd)

end JetStep

open JetStep

/-- Finite presentation at every stage, including repeated nodes, forced
zeros, multiple zeros and the center. Only the unrestricted support is used. -/
theorem hasMasks_univ (hx : D.XiExpansion) : D.HasMasks univ := by
  intro e n N b hb hprev
  by_cases hg : Gaussian (jetAt D.curve e n b)
  · exact Or.inl hg
  right
  have hbox := allowed_box hb
  have hdiff := D.bx04_entire hbox
  have hsym := D.bx04_symmetry hbox
  have hn : iteratedDeriv (level n) (D.curve b) (site e n) ≠ 0 := by
    intro hz
    apply hg
    refine ⟨0, 0, ?_⟩
    change iteratedDeriv (level n) (D.curve b) (site e n) = _
    simp [hz]
  have hcenter : site e n = half → Even (level n) := by
    intro hs
    rw [hs] at hn
    exact central_even hdiff hsym hn
  obtain ⟨m, hm⟩ := target_gap hbox (site e n) (level n) hn hcenter
  have hsep : ∀ y ∈ oldNodes e n,
      node (site e n) ≠ y ∧ node (site e n) ≠ conj y :=
    fun _ hy => (Finset.mem_filter.mp hy).2
  obtain ⟨V, _, hprotect, _, L, hV, hL⟩ :=
    bx08_mask (oldNodes e n) (fun _ => depth n) (node (site e n)) m hsep
  obtain ⟨P, slot, hi, hfresh, hmask, hbase, hroom, hunit⟩ :=
    fresh_block hx hb N V (site e n)
  let B := Finset.univ.image slot
  have hu : atSquare (monicPart b B) (site e n) ≠ 0 := by
    rw [hbase] at hunit
    exact hunit
  rw [← hmask] at hprotect hV
  obtain ⟨hlow, hslope⟩ := target_response hbox hu hm hV hL
  have heven := wave_even hb P slot hi hbase hroom
  have hdir := jet_directions hdiff hsym (wave_diff hbox B P.mask) heven
    (site e n) (level n) hslope
  refine ⟨⟨P, slot, hi, Finset.univ.sup slot, hfresh,
    fun i => Finset.le_sup (f := slot) (Finset.mem_univ i), hbase, hroom,
    iteratedDeriv (level n) (wave D b B P.mask) (site e n), hdir, ?_, ?_⟩⟩
  · intro t j hj
    have hv := old_vanishing hbox hprev hg B P.mask hprotect heven hlow j hj
    change iteratedDeriv (level j) (D.perturbed b B P.mask t) (site e j) =
      iteratedDeriv (level j) (D.curve b) (site e j)
    rw [perturbed_deriv hbox B P.mask t (site e j) (level j)
          (fun i hi' => hv i hi'.le),
        hv (level j) le_rfl, zero_mul, add_zero]
  · intro t
    exact perturbed_deriv hbox B P.mask t (site e n) (level n) hlow

theorem localBlock_univ (hx : D.XiExpansion) : LocalBlock (D.allowed univ) D.curve :=
  localBlock_of_masks (hasMasks_univ hx)

end RiemannWetzel.Spectrum
end
