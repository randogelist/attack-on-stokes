import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Spine.Collision
import CollatzUniformPrefixBound.Spine.Block

/-!
The earlier inverse bits form v, and the later inverse bits form u.
The offset recurrence reads the low bit first. Only the positive mass
pairs enter the indexed family used for the collision estimate.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {n h k m : ℕ}

def jointCode (u : Word n) (v : Word h) : ℕ :=
  2^n * offset v + 3^wt v * offset u

private theorem joint_head (d : Bool) (u : Word n) (v : Word h) :
    jointCode (firstBit n (d,u)) v = 2 * jointCode u v + 3^(wt u+wt v) * d.toNat := by
  unfold jointCode
  rw [offset_head,pow_succ,pow_add]
  ring

theorem jointCode_injective (u x : Word n) (v y : Word h)
    (hw : wt u + wt v = wt x + wt y) (hc : jointCode u v = jointCode x y) :
    u = x ∧ v = y := by
  induction n with
  | zero =>
    simp only [wt,Nat.zero_add] at hw
    simp only [jointCode, offset, pow_zero, one_mul, mul_zero, add_zero] at hc
    exact ⟨Subsingleton.elim _ _,offset_injective v y hw hc⟩
  | succ n ih =>
    obtain ⟨⟨d,u⟩,rfl⟩ := (firstBit n).surjective u
    obtain ⟨⟨e,x⟩,rfl⟩ := (firstBit n).surjective x
    rw [wt_head,wt_head] at hw
    rw [joint_head,joint_head] at hc
    have odd3 (j : ℕ) : (3^j : ℕ) % 2 = 1 := by
      induction j with
      | zero => decide
      | succ j ih' => rw [pow_succ]; omega
    have hde : d = e := by
      have ha := odd3 (wt u + wt v)
      have hb := odd3 (wt x + wt y)
      cases d <;> cases e <;>
        simp only [Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one] at hc <;>
        first | rfl | omega
    subst e
    have he : wt u + wt v = wt x + wt y := by omega
    rw [he] at hc
    have ho : jointCode u v = jointCode x y := by omega
    obtain ⟨hu,hv⟩ := ih u x he ho
    exact ⟨by rw [hu],hv⟩

def countKey (hk : n+h < k) (u : Word n) (v : Word h) : Fin k :=
  ⟨wt u + wt v, lt_of_le_of_lt (Nat.add_le_add (wt_le u) (wt_le v)) hk⟩

def fairLaw (place : Word n → Word h → Fin m) (mass : Word n → Word h → ℝ)
    (b : Fin k) (z : Fin m) : ℝ :=
  ∑ u, ∑ v, if wt u + wt v = b.val ∧ place u v = z then mass u v else 0

/-- Extend an indexed sum by the pairs with zero mass. -/
private theorem live_sum {ι : Type} [Fintype ι] {N : ℕ} (p : ι → ℝ)
    (e : Fin N ≃ {i : ι // 0 < p i}) (hp : ∀ i, 0 ≤ p i)
    (f : ι → ℝ) (hf : ∀ i, p i = 0 → f i = 0) :
    (∑ j, f (e j).val) = ∑ i, f i := by
  calc
    _ = ∑ i : {i : ι // 0 < p i}, f i.val := Equiv.sum_comp e (fun i => f i.val)
    _ = ∑ i ∈ univ.filter (fun i => 0 < p i), f i :=
      (sum_subtype (p := fun i => 0 < p i) (univ.filter (fun i => 0 < p i))
        (fun i => by simp) f).symm
    _ = _ := by
      apply sum_filter_of_ne
      intro i _ hi
      exact lt_of_le_of_ne (hp i) (fun h => hi (hf i h.symm))

theorem atoms_of_fair {a : ℝ} (hk : n+h < k) (w : Fin k → ℝ)
    (place : Word n → Word h → Fin m) (mass : Word n → Word h → ℝ) (U : Word h → ℝ)
    (hm : m ≤ 2^(n+h))
    (hp : ∀ u v, 0 ≤ mass u v ∧ mass u v ≤ 1 / (2:ℝ)^(n+h))
    (hres : ∀ (u x : Word n) (v y : Word h), wt u + wt v = wt x + wt y → place u v = place x y →
      jointCode u v % m = jointCode x y % m)
    (hu : ∀ v, 0 ≤ U v) (hmoment : (∑ v, U v) ≤ 18*a * (2:ℝ)^h)
    (hoff : ∀ u v, 0 < mass u v → (jointCode u v:ℝ) / 2^(n+h) ≤ 1 + U v)
    (hcond : ∀ v, (∑ u, w (countKey hk u v) * mass u v) ≤ (152/100) / (2:ℝ)^h) :
    AtomBounds a w (fairLaw place mass) := by
  let μ (i : Word n × Word h) := mass i.1 i.2
  let N := Fintype.card {i : Word n × Word h // 0 < μ i}
  let e : Fin N ≃ {i : Word n × Word h // 0 < μ i} :=
    (Fintype.equivFin _).symm
  let u (i : Fin N) := (e i).val.1
  let v (i : Fin N) := (e i).val.2
  let E := Fintype.equivFin (Word h)
  let label (i : Fin N) := (countKey hk (u i) (v i), place (u i) (v i))
  let p (i : Fin N) := mass (u i) (v i)
  let code (i : Fin N) := jointCode (u i) (v i)
  have active (i : Fin N) : 0 < p i := (e i).property
  have reindex (f : Word n → Word h → ℝ) (hf : ∀ x y, mass x y = 0 → f x y = 0) :
      (∑ i, f (u i) (v i)) = ∑ x, ∑ y, f x y := by
    exact (live_sum μ e (fun j => (hp j.1 j.2).1) (fun j => f j.1 j.2)
      (fun j => hf j.1 j.2)).trans (Fintype.sum_prod_type (fun j : Word n × Word h => f j.1 j.2))
  have counts (i j : Fin N) (hl : label i = label j) :
      wt (u i) + wt (v i) = wt (u j) + wt (v j) :=
    congrArg (fun q : Fin k × Fin m => q.1.val) hl
  have card : (Fintype.card (Word h) : ℝ) = (2:ℝ)^h := by
    simp [Word,Fintype.card_fun]
  refine ⟨N,Fintype.card (Word h),label,fun i => (code i:ℝ)/2^(n+h),p,
    fun _ => 2^(n+h),code,fun i => E (v i),fun b => U (E.symm b),fun _ => 1/2^h,
    ?_,fun i => (active i).le,?_,fun i => (hp (u i) (v i)).2,?_,?_,?_,
    fun b => hu (E.symm b),?_,?_,?_,?_⟩
  · intro b z
    let f (x : Word n) (y : Word h) :=
      if wt x + wt y = b.val ∧ place x y = z then mass x y else 0
    have he := reindex f (fun x y hxy => by simp [f,hxy])
    unfold fairLaw binMass binAtoms
    rw [sum_filter]
    refine he.symm.trans ?_
    refine sum_congr rfl ?_
    intro i _
    have hiff : label i = (b,z) ↔ wt (u i) + wt (v i) = b.val ∧ place (u i) (v i) = z := by
      simp only [label,Prod.mk.injEq,Fin.ext_iff,countKey]
    by_cases hi : label i = (b,z)
    · simp only [f,p,if_pos hi,if_pos (hiff.mp hi)]
    · simp only [f,p,if_neg hi,if_neg (mt hiff.mpr hi)]
  · intro _
    change (m : ℝ) ≤ (2:ℝ)^(n+h)
    exact_mod_cast hm
  · intro i
    field_simp
  · intro i j hl
    exact hres _ _ _ _ (counts i j hl) (congrArg Prod.snd hl)
  · intro i j hl he
    obtain ⟨h₁,h₂⟩ := jointCode_injective (u i) (u j) (v i) (v j) (counts i j hl) he
    exact e.injective (Subtype.ext (Prod.ext h₁ h₂))
  · intro i
    change (jointCode (u i) (v i) : ℝ) / 2^(n+h) ≤ 1 + U (E.symm (E (v i)))
    rw [E.symm_apply_apply]
    exact hoff (u i) (v i) (active i)
  · intro b
    obtain ⟨y,rfl⟩ := E.surjective b
    let f (x : Word n) (t : Word h) :=
      if E t = E y then w (countKey hk x t) * mass x t else 0
    have he := reindex f (fun x t hxt => by simp [f,hxt])
    have hb : (∑ i, f (u i) (v i)) ≤ (152/100) * (1/(2:ℝ)^h) := by
      rw [he, ← mul_div_assoc, mul_one]
      simpa [f,E.injective.eq_iff] using hcond y
    refine le_trans (le_of_eq ?_) hb
    unfold binAtoms
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : E (v i) = E y
    · simp only [f,label,p,if_pos hi]
    · simp only [f,label,p,if_neg hi]
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,card]
    have hp' : (0:ℝ) < 2^h := by positivity
    rw [← mul_div_assoc,mul_one,div_self hp'.ne']
  · rw [← sum_mul,Equiv.sum_comp E.symm U,← mul_div_assoc,mul_one]
    exact (div_le_iff₀ (by positivity)).mpr hmoment

end CollatzDeltaOne.Positive.Single.Steering
end
