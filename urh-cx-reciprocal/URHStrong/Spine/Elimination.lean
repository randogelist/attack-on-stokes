import URHStrong.Spine.Arithmetic
import URHStrong.Spine.LDL

/-!
The block is a rational subspace for either choice of polynomial.
Positivity on it makes the restricted pairing an isomorphism to its dual.
The remaining test therefore concerns exactly the orthogonal subspace.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong
open URHConditional (Code Pass grid)

private theorem grid_comm (c : Code) (m i j : ℕ) :
    grid c m i j = grid c m j i := by
  by_cases hij : i = j
  · subst j
    rfl
  unfold grid
  rw [if_neg hij, if_neg (Ne.symm hij),
    add_comm (URHConditional.sample c m i) (URHConditional.sample c m j),
    show (11 : ℚ) + (i : ℚ) + (j : ℚ) = (11 : ℚ) + (j : ℚ) + (i : ℚ) by ring]

private theorem strict_of_margin {c : Code} {m : ℕ} (hm : 1 ≤ m)
    {v : Fin m → ℚ} (hv : v ≠ 0) (H : Margin c m v) :
    0 < pairing c m v v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have he : 0 < energy v := by
    unfold energy
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have hm' : (0 : ℚ) < m := by exact_mod_cast (show 0 < m from hm)
  exact lt_of_lt_of_le (div_pos he (by positivity : 0 < 2 * (m : ℚ)^2)) H

private theorem pass_of_strict (c : Code) (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ v : Fin m → ℚ, v ≠ 0 → 0 < pairing c m v v) : Pass c m := by
  exact ⟨hm, LDL.factors_of_pos (n := m) (fun i j => grid c m i.val j.val)
    (fun i j => grid_comm c m i.val j.val) H⟩

theorem pass_of_margin (c : URHConditional.Code) (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ v : Fin m → ℚ, Margin c m v) : URHConditional.Pass c m :=
  pass_of_strict c m hm fun v hv => strict_of_margin hm hv (H v)

private theorem poly_add' {m : ℕ} (u v : Fin m → ℚ) (x : ℚ) :
    poly (u + v) x = poly u x + poly v x := by
  simp only [poly, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem poly_smul' {m : ℕ} (r : ℚ) (u : Fin m → ℚ) (x : ℚ) :
    poly (r • u) x = r * poly u x := by
  simp only [poly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private def blockSpace (m h : ℕ) (mode : Bool) : Submodule ℚ (Fin m → ℚ) where
  carrier := {u | Block mode h u}
  zero_mem' := by
    change Block mode h (0 : Fin m → ℚ)
    refine ⟨0, ?_⟩
    intro j
    simp [poly]
  add_mem' := by
    intro u v hu hv
    change Block mode h u at hu
    change Block mode h v at hv
    change Block mode h (u + v)
    obtain ⟨p,hp⟩ := hu
    obtain ⟨q,hq⟩ := hv
    refine ⟨p + q, ?_⟩
    intro j
    rw [poly_add' u v, poly_add' p q, hp j, hq j, mul_add]
  smul_mem' := by
    intro r u hu
    change Block mode h u at hu
    change Block mode h (r • u)
    obtain ⟨p,hp⟩ := hu
    refine ⟨r • p, ?_⟩
    intro j
    rw [poly_smul' r u, poly_smul' r p, hp j]
    ring

private theorem pairing_comm' (c : Code) (m : ℕ) (u v : Fin m → ℚ) :
    pairing c m u v = pairing c m v u := by
  unfold pairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [grid_comm c m i.val j.val]
  ring

private theorem pairing_add' (c : Code) (m : ℕ) (u v w : Fin m → ℚ) :
    pairing c m (u+v) w = pairing c m u w + pairing c m v w := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem pairing_sub' (c : Code) (m : ℕ) (u v w : Fin m → ℚ) :
    pairing c m (u-v) w = pairing c m u w - pairing c m v w := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem pairing_smul' (c : Code) (m : ℕ) (r : ℚ) (u v : Fin m → ℚ) :
    pairing c m (r • u) v = r * pairing c m u v := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private def restriction (c : Code) {m : ℕ} (W : Submodule ℚ (Fin m → ℚ)) :
    (Fin m → ℚ) →ₗ[ℚ] Module.Dual ℚ W where
  toFun u :=
    { toFun := fun w => pairing c m u w.val
      map_add' := by
        intro v w
        change pairing c m u (v.val + w.val) = pairing c m u v.val + pairing c m u w.val
        rw [pairing_comm' c m u (v.val + w.val), pairing_add',
          pairing_comm' c m v.val u, pairing_comm' c m w.val u]
      map_smul' := by
        intro r w
        change pairing c m u (r • w.val) = r * pairing c m u w.val
        rw [pairing_comm' c m u (r • w.val), pairing_smul', pairing_comm' c m w.val u] }
  map_add' := by
    intro u v
    exact LinearMap.ext fun w : W => pairing_add' c m u v w.val
  map_smul' := by
    intro r u
    exact LinearMap.ext fun w : W => pairing_smul' c m r u w.val

private theorem orthogonal_split (c : Code) {m : ℕ} (W : Submodule ℚ (Fin m → ℚ))
    (hpos : ∀ u ∈ W, u ≠ 0 → 0 < pairing c m u u) (v : Fin m → ℚ) :
    ∃ u ∈ W, ∀ w ∈ W, pairing c m (v-u) w = 0 := by
  let B := restriction c W
  let L : W →ₗ[ℚ] Module.Dual ℚ W := B.comp W.subtype
  have hi : Function.Injective L := by
    intro u w he
    by_contra hne
    let x := u - w
    have hx : x.val ≠ 0 := by
      intro hz
      have hx0 : x = 0 := Subtype.ext hz
      exact hne (sub_eq_zero.mp hx0)
    have hL : L x = 0 := by
      unfold x
      rw [map_sub, he, sub_self]
    have hz : (L x) x = 0 := by simp only [hL, LinearMap.zero_apply]
    exact (hpos x.val x.property hx).ne' hz
  have hdim : Module.finrank ℚ W = Module.finrank ℚ (Module.Dual ℚ W) :=
    (Subspace.dual_finrank_eq (K := ℚ) (V := ↥W)).symm
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hdim).mp hi
  obtain ⟨u,hu⟩ := hs (B v)
  refine ⟨u.val,u.property,?_⟩
  intro w hw
  let y : W := ⟨w,hw⟩
  change (B (v - u.val)) y = 0
  rw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr (congrArg (fun f : Module.Dual ℚ W => f y) hu.symm)

theorem pass_iff_residual (c : URHConditional.Code) (m h : ℕ) (mode : Bool)
    (hm : 1 ≤ m) (H : ∀ v : Fin m → ℚ, Block mode h v → Margin c m v) :
    URHConditional.Pass c m ↔ Residual c m h mode := by
  constructor
  · intro hp v hv _
    exact LDL.pos_of_factors (A := fun i j : Fin m => grid c m i.val j.val) hp.2 v hv
  intro hr
  apply pass_of_strict c m hm
  intro v hv
  let W := blockSpace m h mode
  have hpos : ∀ u ∈ W, u ≠ 0 → 0 < pairing c m u u :=
    fun u hu hn => strict_of_margin hm hn (H u hu)
  obtain ⟨u,hu,ho⟩ := orthogonal_split c W hpos v
  by_cases he : v - u = 0
  · have hvW : v ∈ W := by rw [sub_eq_zero.mp he]; exact hu
    exact hpos v hvW hv
  have hres : 0 < pairing c m (v-u) (v-u) := hr _ he ho
  have hu0 : 0 ≤ pairing c m u u := by
    by_cases hz : u = 0
    · simp [hz, pairing]
    exact (hpos u hu hz).le
  have e := ho u hu
  rw [pairing_sub'] at e
  have hsplit : pairing c m (v-u) (v-u) = pairing c m v v - pairing c m u u := by
    rw [pairing_sub' c m v u (v-u), pairing_comm' c m v (v-u), pairing_comm' c m u (v-u),
      pairing_sub' c m v u v, pairing_sub' c m v u u, pairing_comm' c m u v]
    linarith only [e]
  rw [hsplit] at hres
  linarith only [hu0,hres]

end URHStrong
end
