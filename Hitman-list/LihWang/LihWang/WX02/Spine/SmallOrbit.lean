import LihWang.WX02.Spine.Linearize

/-!
Square matrices of orders four, five and six. Use the same word encoding
as the six-row replay but average over two permutations of the actual
order and over transposition. The weight d n is retained throughout.
-/

noncomputable section
namespace LihWang.WX02.SmallReplay
open SixReplay Finset

variable {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}

def ix (n : ℕ) [NeZero n] (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

def cell (A : Matrix (Fin n) (Fin n) ℝ) (σ τ : Equiv.Perm (Fin n)) (a : ℕ) : ℝ :=
  X A (σ (ix n (a / 10))) (τ (ix n (a % 10)))

def turn (ρ κ : Equiv.Perm (Fin n)) (a : ℕ) : ℕ :=
  10 * (ρ (ix n (a / 10))).val + (κ (ix n (a % 10))).val

def flip (n : ℕ) [NeZero n] (a : ℕ) : ℕ :=
  10 * (ix n (a % 10)).val + (ix n (a / 10)).val

def direct (A : Matrix (Fin n) (Fin n) ℝ) (e : List ℕ) : ℝ :=
  (d n / (n.factorial : ℝ)^2) *
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), monomial e (cell A σ τ)

def orbit (A : Matrix (Fin n) (Fin n) ℝ) (e : List ℕ) : ℝ :=
  (direct A e + direct A.transpose e) / 2

theorem cell_pair (hn : n ≤ 6) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    cell A σ τ (10 * i.val + j.val) = X A (σ i) (τ j) := by
  have hr : ix n ((10 * i.val + j.val) / 10) = i := by
    apply Fin.ext
    change ((10 * i.val + j.val) / 10) % n = i.val
    rw [show (10 * i.val + j.val) / 10 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hc : ix n ((10 * i.val + j.val) % 10) = j := by
    apply Fin.ext
    change ((10 * i.val + j.val) % 10) % n = j.val
    rw [show (10 * i.val + j.val) % 10 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
  rw [cell,hr,hc]

theorem direct_rename (hn : n ≤ 6) (A : Matrix (Fin n) (Fin n) ℝ)
    (e : List ℕ) (ρ κ : Equiv.Perm (Fin n)) :
    direct A (e.map (turn ρ κ)) = direct A e := by
  unfold direct
  apply congrArg (fun w : ℝ => d n / (n.factorial : ℝ)^2 * w)
  refine Fintype.sum_equiv (Equiv.equivCongr ρ.symm (Equiv.refl (Fin n))) _ _ ?_
  intro σ
  refine Fintype.sum_equiv (Equiv.equivCongr κ.symm (Equiv.refl (Fin n))) _ _ ?_
  intro τ
  have h : cell A σ τ ∘ turn ρ κ = cell A (ρ.trans σ) (κ.trans τ) := by
    funext a
    rw [Function.comp_apply, turn, cell_pair hn] <;> rfl
  unfold monomial
  rw [List.map_map,h] <;> rfl

theorem direct_flip (hn : n ≤ 6) (A : Matrix (Fin n) (Fin n) ℝ)
    (e : List ℕ) : direct A (e.map (flip n)) = direct A.transpose e := by
  unfold direct
  apply congrArg (fun w : ℝ => d n / (n.factorial : ℝ)^2 * w)
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro τ _
  refine sum_congr rfl ?_
  intro σ _
  have h : cell A σ τ ∘ flip n = cell A.transpose τ σ := by
    funext a
    rw [Function.comp_apply, flip, cell_pair hn] <;> rfl
  unfold monomial
  rw [List.map_map,h]

theorem direct_zero (hn : n ≤ 6) (hA : DS A) (c : Fin n) (e : List ℕ) :
    (∑ i : Fin n, direct A ((10 * i.val + c.val)::e)) = 0 := by
  unfold direct
  rw [← mul_sum, sum_comm]
  refine mul_eq_zero.mpr (Or.inr ?_)
  refine sum_eq_zero ?_
  intro σ _
  rw [sum_comm]
  refine sum_eq_zero ?_
  intro τ _
  have hs : (∑ i, X A (σ i) (τ c)) = 0 :=
    (Fintype.sum_equiv σ (fun i => X A (σ i) (τ c))
      (fun i => X A i (τ c)) (fun _ => rfl)).trans (X_col_sum hA (τ c))
  simp only [monomial, List.map_cons, List.prod_cons, cell_pair hn]
  rw [← sum_mul, hs, zero_mul]

/-- Linear rules suffice even when the tail contains all n row labels.
In that case the marginal identity supplies a relation between words. -/
structure Laws (n : ℕ) [NeZero n] (L : WordValues) : Prop where
  reorder : ∀ {e f : List ℕ}, e.Perm f → L e = L f
  relabel : ∀ (e : List ℕ) (ρ κ : Equiv.Perm (Fin n)), L (e.map (turn ρ κ)) = L e
  transpose : ∀ e : List ℕ, L (e.map (flip n)) = L e
  marginal : ∀ (c : Fin n) (e : List ℕ), (∑ i : Fin n, L ((10 * i.val + c.val)::e)) = 0

theorem laws_orbit (hn : n ≤ 6) (hA : DS A) : Laws n (orbit A) where
  reorder := by
    intro e f hef
    have h : monomial e = monomial f := funext fun x => (hef.map x).prod_eq
    unfold orbit direct
    rw [h]
  relabel := by
    intro e ρ κ
    unfold orbit
    rw [direct_rename hn, direct_rename hn]
  transpose := by
    intro e
    unfold orbit
    rw [direct_flip hn, direct_flip hn, Matrix.transpose_transpose, add_comm]
  marginal := by
    intro c e
    unfold orbit
    rw [← Finset.sum_div, sum_add_distrib, direct_zero hn hA,
      direct_zero hn (ds_transpose hA), zero_add, zero_div]

theorem direct_assess (A : Matrix (Fin n) (Fin n) ℝ) (f : Form) :
    assess (direct A) f =
      (d n / (n.factorial : ℝ)^2) *
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          assess (point (cell A σ τ)) f := by
  induction f with
  | nil => simp [assess]
  | cons a f ih =>
    simp only [assess_cons]
    rw [ih]
    simp only [direct, point, sum_add_distrib, ← mul_sum]
    ring

theorem orbit_generator (hA : DS A) (g : Generator) :
    0 ≤ assess (orbit A) (expanded g) := by
  have h (f : Form) : assess (orbit A) f =
      (assess (direct A) f + assess (direct A.transpose) f) / 2 := by
    induction f with
    | nil => simp [assess]
    | cons a f ih =>
      simp only [assess_cons]
      rw [ih]
      unfold orbit
      ring
  have he {B : Matrix (Fin n) (Fin n) ℝ} (hb : DS B) :
      0 ≤ assess (direct B) (expanded g) := by
    rw [direct_assess]
    refine mul_nonneg (div_nonneg (uniform_nonneg n) (sq_nonneg _)) ?_
    refine sum_nonneg fun σ _ => sum_nonneg fun τ _ => ?_
    rw [assess_expanded]
    exact value_nonneg _ _ (fun a => X_lower hb _ _)
  rw [h]
  exact div_nonneg (add_nonneg (he hA) (he (ds_transpose hA))) (by norm_num)

/-- A second use of the ordered-tuple projection removes the row and
column permutation completions with the same multiplicity. -/
private theorem project_two {k : ℕ} (u : Fin k ↪ Fin n)
    (f : (Fin k ↪ Fin n) → (Fin k ↪ Fin n) → ℝ) :
    (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      f (u.trans σ.toEmbedding) (u.trans τ.toEmbedding)) * (n.descFactorial k : ℝ)^2 =
       (n.factorial : ℝ)^2 * ∑ i, ∑ j, f i j := by
  have avg (g : (Fin k ↪ Fin n) → ℝ) :
      (∑ σ : Equiv.Perm (Fin n), g (u.trans σ.toEmbedding)) * (n.descFactorial k : ℝ) =
      (n.factorial : ℝ) * ∑ x, g x := by
    have h := Blocks.perm_average u g
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_perm, Fintype.card_fin] at h
    exact h
  have hi (σ : Equiv.Perm (Fin n)) := avg (f (u.trans σ.toEmbedding))
  rw [sq, ← mul_assoc, Finset.sum_mul]
  simp only [hi, ← Finset.mul_sum]
  have hf := avg (fun i => ∑ j, f i j)
  rw [mul_assoc, hf, sq, mul_assoc]

theorem orbit_coeff (hn : n ≤ 6) (A : Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (hk : k ≤ n) :
    coeff A k = (n.choose k : ℝ) * orbit A (diagEdges k) := by
  let u : Fin k ↪ Fin n := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, by
    intro i j h
    have hv := congrArg (fun z : Fin n => z.val) h
    exact Fin.ext hv⟩
  have hp (i : Fin k) : ix n i.val = u i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hk)
  have he (σ τ : Equiv.Perm (Fin n)) :
      monomial (diagEdges k) (cell A σ τ) = ∏ i : Fin k, X A (σ (u i)) (τ (u i)) := by
    rw [diag_product]
    refine prod_congr rfl ?_
    intro i _
    rw [cell, show 11 * i.val / 10 = i.val by omega,
      show 11 * i.val % 10 = i.val by omega, hp]
  have hsym : (diagEdges k).map (flip n) = diagEdges k := by
    unfold diagEdges
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro i hi
    have hi' := List.mem_range.mp hi
    have hh : (ix n i).val = i := Nat.mod_eq_of_lt (hi'.trans_le hk)
    rw [Function.comp_apply, flip, show 11*i%10 = i by omega, show 11*i/10 = i by omega, hh]
    omega
  have hdir : orbit A (diagEdges k) = direct A (diagEdges k) := by
    unfold orbit
    rw [← direct_flip hn A, hsym]
    ring
  have hsum : (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      monomial (diagEdges k) (cell A σ τ)) * (n.descFactorial k : ℝ)^2 =
      (n.factorial : ℝ)^2 * ordered A k := by
    simp only [he]
    exact project_two u (fun i j => ∏ b : Fin k, X A (i b) (j b))
  have hd : direct A (diagEdges k) * (n.descFactorial k : ℝ)^2 = d n * ordered A k := by
    unfold direct
    rw [mul_assoc, hsum, ← mul_assoc]
    have hnf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnf.ne')]
  have hf : (k.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  have hg : (n.descFactorial k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)).ne'
  refine mul_right_cancel₀ (mul_ne_zero hf hg) ?_
  rw [coeff_ordered A (Nat.pos_of_ne_zero (NeZero.ne n)) hk, hdir]
  change d n * ordered A k = _
  rw [← hd, Nat.descFactorial_eq_factorial_mul_choose n k, Nat.cast_mul]
  ring

end LihWang.WX02.SmallReplay
end
