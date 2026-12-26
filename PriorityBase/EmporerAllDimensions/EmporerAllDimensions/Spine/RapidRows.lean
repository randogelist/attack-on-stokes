import EmporerAllDimensions.Spine.RapidProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
The space s of real rapid sequences is stable under uniformly applying a
continuous linear operator on every row of a rapidly decreasing double
sequence. Both directions use the actual topology of the native target.
-/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.RapidRows

open AttackOnStokes.Bridges.DomainFrechetIsomorphism RealSlots Filter
open scoped BigOperators Topology

attribute [local instance] rapidTopology

private def levels : rapidSpace →ₗ[ℝ] (ℕ → lp (fun _ : ℕ => ℝ) 1) where
  toFun := rapidLevel
  map_add' x y := by
    funext m
    ext n
    change rapidWeight m n • (x.val n + y.val n) =
      rapidWeight m n • x.val n + rapidWeight m n • y.val n
    rw [smul_add]
  map_smul' r x := by
    funext m
    ext n
    change rapidWeight m n • (r • x.val n) = r • rapidWeight m n • x.val n
    rw [smul_comm]

theorem rapidGroup : IsTopologicalAddGroup rapidSpace :=
  Topology.IsInducing.topologicalAddGroup levels ⟨rfl⟩

attribute [local instance] rapidGroup

def mass (m : ℕ) (u : rapidSpace) : ℝ := rapidMass m u.val

theorem mass_nn (m : ℕ) (u : rapidSpace) : 0 ≤ mass m u :=
  (norm_nonneg _).trans_eq (norm_rapidLevel u m)

theorem mass_mono {l m : ℕ} (h : l ≤ m) (u : rapidSpace) : mass l u ≤ mass m u := by
  have hl : Summable (fun n => rapidWeight l n * ‖u.val n‖) := u.property l
  have hm : Summable (fun n => rapidWeight m n * ‖u.val n‖) := u.property m
  refine hl.tsum_le_tsum ?_ hm
  intro n
  unfold rapidWeight
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) h) (norm_nonneg _)

theorem mass_smul (m : ℕ) (r : ℝ) (u : rapidSpace) :
    mass m (r • u) = ‖r‖ * mass m u := by
  unfold mass
  rw [← norm_rapidLevel, ← norm_rapidLevel]
  change ‖levels (r • u) m‖ = ‖r‖ * ‖levels u m‖
  rw [map_smul, Pi.smul_apply, norm_smul]

/-- Every continuous endomorphism has a finite loss of moments at each order. -/
theorem finite_loss (P : rapidSpace →L[ℝ] rapidSpace) (m : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, mass m (P x) ≤ C * mass k x := by
  by_contra! h
  have bad (n : ℕ) : ∃ v, mass n v < 1 / ((n : ℝ) + 1) ∧ mass m (P v) = 1 := by
    obtain ⟨x,hx⟩ := h n ((n : ℝ) + 1) (by positivity)
    have hpos : 0 < mass m (P x) :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (mass_nn _ _)) hx
    refine ⟨(mass m (P x))⁻¹ • x, ?_, ?_⟩
    · rw [mass_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul,
        div_lt_div_iff₀ hpos (by positivity), one_mul, mul_comm]
      exact hx
    · rw [map_smul, mass_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
  choose v hv hv' using bad
  have ht : Tendsto v atTop (𝓝 0) := by
    apply (tendsto_rapid atTop v 0).mpr
    intro k
    simp only [sub_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => mass_nn k (v n)) ?_
    exact (eventually_ge_atTop k).mono fun n hn => (mass_mono hn (v n)).trans (hv n).le
  have ht' : Tendsto (fun n => P (v n)) atTop (𝓝 0) := by
    simpa only [map_zero, Function.comp_def] using (P.continuous.tendsto 0).comp ht
  have hm := (tendsto_rapid atTop (fun n => P (v n)) 0).mp ht' m
  simp only [sub_zero] at hm
  change Tendsto (fun n => mass m (P (v n))) atTop (𝓝 0) at hm
  simp only [hv'] at hm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hm)

theorem continuous_of_loss (f : rapidSpace →ₗ[ℝ] rapidSpace)
    (h : ∀ m : ℕ, ∃ k : ℕ, ∃ C : ℝ, ∀ x, mass m (f x) ≤ C * mass k x) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (tendsto_rapid (𝓝 b) f (f b)).mpr
  intro m
  obtain ⟨k,C,hC⟩ := h m
  have ht := ((tendsto_rapid (𝓝 b) id b).mp tendsto_id k).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero (fun x => mass_nn _ _) ?_ ht
  intro x
  rw [← map_sub]
  exact hC (x-b)

private def extract (i : ℕ) (u : rapidSpace) (j : ℕ) := u.val (Nat.pair i j)

private theorem extract_bound (i : ℕ) (u : rapidSpace) (m : ℕ) :
    Summable (fun j => rapidWeight m j * ‖extract i u j‖) ∧
    rapidMass m (extract i u) ≤ mass m u := by
  refine subseries (f := fun j => rapidWeight m j * ‖extract i u j‖)
    (g := fun n => rapidWeight m n * ‖u.val n‖) (Nat.pair i)
    (fun j k h => (Nat.pair_eq_pair.mp h).2)
    (fun _ => by unfold rapidWeight; positivity) (fun _ => by unfold rapidWeight; positivity)
    (fun j => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (u.property m)
  unfold rapidWeight
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_left (Nat.right_le_pair i j) 1) _

private def rowLinear (i : ℕ) : rapidSpace →ₗ[ℝ] rapidSpace where
  toFun u := ⟨extract i u, fun m => (extract_bound i u m).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (i : ℕ) : rapidSpace →L[ℝ] rapidSpace where
  toLinearMap := rowLinear i
  cont := continuous_of_loss _ fun m =>
    ⟨m,1,fun u => by rw [one_mul]; exact (extract_bound i u m).2⟩

@[simp] theorem row_val (u : rapidSpace) (i j : ℕ) :
    (row i u).val j = u.val (Nat.pair i j) := rfl

theorem rows_ext {x y : rapidSpace} (h : ∀ i, row i x = row i y) : x = y := by
  apply Subtype.ext
  funext n
  obtain ⟨⟨i,j⟩,rfl⟩ := Nat.pairEquiv.surjective n
  exact congrArg (fun z : rapidSpace => z.val j) (h i)

theorem row_bound (u : rapidSpace) (i m k : ℕ) :
    rapidWeight m i * mass k (row i u) ≤ mass (m+k) u := by
  unfold mass rapidMass
  rw [← tsum_mul_left]
  refine (subseries (f := fun j => rapidWeight m i *
    (rapidWeight k j * ‖(row i u).val j‖))
    (g := fun n => rapidWeight (m+k) n * ‖u.val n‖) (Nat.pair i)
    (fun j k h => (Nat.pair_eq_pair.mp h).2)
    (fun _ => by unfold rapidWeight; positivity) (fun _ => by unfold rapidWeight; positivity)
    ?_ (u.property (m+k))).2
  intro j
  rw [row_val, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold rapidWeight
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_left (Nat.left_le_pair i j) 1) _)
    (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_left (Nat.right_le_pair i j) 1) _) (by positivity) (by positivity)

private theorem pair_weight (i j m : ℕ) :
    rapidWeight m (Nat.pair i j) ≤ rapidWeight (2*m) i * rapidWeight (2*m) j := by
  have ht : 1 + Nat.pair i j ≤ ((1+i)*(1+j))^2 := by
    have hu : max i j + 1 ≤ (1+i)*(1+j) := by
      rw [add_mul, one_mul, mul_add, mul_one]
      omega
    rw [Nat.add_comm 1]
    exact (Nat.succ_le_of_lt (Nat.pair_lt_max_add_one_sq i j)).trans (Nat.pow_le_pow_left hu 2)
  unfold rapidWeight
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) _

private def decay (i : ℕ) : ℝ := 1 / (1 + (i : ℝ)) ^ 2

private theorem summable_decay : Summable decay := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have h' := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr h
  change Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2)
  exact h'.congr (fun n => by simp [add_comm])

def flatten (u : ℕ → rapidSpace) (n : ℕ) : ℝ := (u n.unpair.1).val n.unpair.2

private def envelope (u : ℕ → rapidSpace) (m : ℕ) (p : ℕ × ℕ) : ℝ :=
  rapidWeight (2*m) p.1 * (rapidWeight (2*m) p.2 * ‖(u p.1).val p.2‖)

private theorem envelope_nonneg (u : ℕ → rapidSpace) (m : ℕ) (p : ℕ × ℕ) :
    0 ≤ envelope u m p := by
  unfold envelope rapidWeight
  positivity

private theorem envelope_row (u : ℕ → rapidSpace) (m i : ℕ) (C : ℝ)
    (hi : rapidWeight (2*m+2) i * mass (2*m) (u i) ≤ C) :
    (∑' j, envelope u m (i,j)) ≤ decay i * C := by
  change (∑' j, rapidWeight (2*m) i * (rapidWeight (2*m) j * ‖(u i).val j‖)) ≤ _
  rw [tsum_mul_left]
  change rapidWeight (2*m) i * mass (2*m) (u i) ≤ decay i * C
  unfold rapidWeight at hi
  rw [pow_add, mul_right_comm] at hi
  unfold rapidWeight decay
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hi

set_option maxHeartbeats 600000 in
private theorem envelope_bound (u : ℕ → rapidSpace) (m : ℕ) (C : ℝ)
    (h : ∀ i, rapidWeight (2*m+2) i * mass (2*m) (u i) ≤ C) :
    Summable (envelope u m) ∧ (∑' p, envelope u m p) ≤ (∑' i, decay i) * C := by
  have hs (i : ℕ) : Summable (fun j => envelope u m (i,j)) :=
    (show Summable (fun j => rapidWeight (2*m) j * ‖(u i).val j‖) from
      (u i).property (2*m)).mul_left (rapidWeight (2*m) i)
  have hb (i : ℕ) := envelope_row u m i C (h i)
  have hd := summable_decay.mul_right C
  have hc : Summable (fun i => ∑' j, envelope u m (i,j)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => envelope_nonneg u m (i,j)) hb hd
  have hG := (summable_prod_of_nonneg (f := envelope u m) (envelope_nonneg u m)).mpr ⟨hs,hc⟩
  refine ⟨hG, ?_⟩
  rw [hG.tsum_prod, ← tsum_mul_right]
  exact hc.tsum_le_tsum hb hd

private theorem flatten_term_le (u : ℕ → rapidSpace) (m n : ℕ) :
    rapidWeight m n * ‖flatten u n‖ ≤ envelope u m (Nat.pairEquiv.symm n) := by
  change rapidWeight m n * ‖(u n.unpair.1).val n.unpair.2‖ ≤
    rapidWeight (2*m) n.unpair.1 * (rapidWeight (2*m) n.unpair.2 * ‖(u n.unpair.1).val n.unpair.2‖)
  have hw := pair_weight n.unpair.1 n.unpair.2 m
  rw [Nat.pair_unpair] at hw
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

set_option maxHeartbeats 600000 in
theorem flatten_bound (u : ℕ → rapidSpace) (m : ℕ) (C : ℝ)
    (h : ∀ i, rapidWeight (2*m+2) i * mass (2*m) (u i) ≤ C) :
    Summable (fun n => rapidWeight m n * ‖flatten u n‖) ∧
    rapidMass m (flatten u) ≤ (∑' i, decay i) * C := by
  obtain ⟨hG,he⟩ := envelope_bound u m C h
  obtain ⟨h1,h2⟩ := subseries (f := fun n => rapidWeight m n * ‖flatten u n‖)
    (g := envelope u m) Nat.pairEquiv.symm Nat.pairEquiv.symm.injective
    (fun _ => by unfold rapidWeight; positivity) (envelope_nonneg u m) (flatten_term_le u m) hG
  exact ⟨h1,h2.trans he⟩

/-- Sufficient uniform row bound for assembling a continuous map into s. -/
def Controlled (U : ℕ → rapidSpace →L[ℝ] rapidSpace) : Prop :=
  ∀ m k : ℕ, ∃ l : ℕ, ∃ C : ℝ, ∀ x i, rapidWeight m i * mass k (U i x) ≤ C * mass l x

private def buildLinear (U : ℕ → rapidSpace →L[ℝ] rapidSpace) (h : Controlled U) :
    rapidSpace →ₗ[ℝ] rapidSpace where
  toFun x := ⟨flatten (fun i => U i x), fun m => by
    obtain ⟨l,C,hC⟩ := h (2*m+2) (2*m)
    exact (flatten_bound (fun i => U i x) m _ (hC x)).1⟩
  map_add' x y := by
    apply Subtype.ext
    funext n
    change (U n.unpair.1 (x+y)).val n.unpair.2 =
      (U n.unpair.1 x + U n.unpair.1 y).val n.unpair.2
    rw [map_add]
  map_smul' a x := by
    apply Subtype.ext
    funext n
    change (U n.unpair.1 (a • x)).val n.unpair.2 =
      (a • U n.unpair.1 x).val n.unpair.2
    rw [map_smul]

def build (U : ℕ → rapidSpace →L[ℝ] rapidSpace) (h : Controlled U) :
    rapidSpace →L[ℝ] rapidSpace where
  toLinearMap := buildLinear U h
  cont := by
    apply continuous_of_loss
    intro m
    obtain ⟨l,C,hC⟩ := h (2*m+2) (2*m)
    refine ⟨l,(∑' i, decay i) * C,fun x => ?_⟩
    rw [mul_assoc]
    exact (flatten_bound (fun i => U i x) m _ (hC x)).2

@[simp] theorem row_build (U : ℕ → rapidSpace →L[ℝ] rapidSpace) (h : Controlled U)
    (x : rapidSpace) (i : ℕ) : row i (build U h x) = U i x := by
  apply Subtype.ext
  funext j
  change flatten (fun n => U n x) (Nat.pair i j) = (U i x).val j
  simp only [flatten, Nat.unpair_pair]

end EmporerAllDimensions.RapidRows
end
