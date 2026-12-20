import FRONTIER_PRIME.Spine.ThreeForms

/-! Each good prime contributes three distinct roots. The Chinese remainder
equivalence combines these counts for a finite set of good primes. -/
noncomputable section
namespace FrontierPrime.TW
set_option autoImplicit false

private def zforms (a b : ℕ) {n : ℕ} (x : ZMod n) : ZMod n :=
  x * ((a : ZMod n) * x + 1) * ((b : ZMod n) * ((a : ZMod n) * x + 1) + 1)

private def residues (a b n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter (fun x => zforms a b x = 0)

private theorem mem_residues {a b n : ℕ} [NeZero n] {x : ZMod n} :
    x ∈ residues a b n ↔ zforms a b x = 0 := by
  simp [residues]

private theorem cast_forms (a b n t : ℕ) :
    n ∣ forms a b t ↔ zforms a b (t : ZMod n) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [forms, zforms, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

private theorem count_mod (a b n : ℕ) [NeZero n] :
    ((Finset.range n).filter (fun t => n ∣ forms a b t)).card =
      (residues a b n).card := by
  refine Finset.card_bij' (fun (t : ℕ) _ => (t : ZMod n))
    (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_residues.mpr ((cast_forms a b n t).mp (Finset.mem_filter.mp ht).2)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x),
      (cast_forms a b n x.val).mpr ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact mem_residues.mp hx
  · intro t ht
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
  · intro x _
    exact ZMod.natCast_zmod_val x

private theorem residues_mul (a b m n : ℕ) [NeZero m] [NeZero n]
    (hc : Nat.Coprime m n) :
    (residues a b (m * n)).card = (residues a b m).card * (residues a b n).card := by
  rw [← Finset.card_product]
  let e := ZMod.chineseRemainder hc
  refine Finset.card_bijective e e.bijective ?_
  intro x
  rw [mem_residues, Finset.mem_product, mem_residues, mem_residues]
  have he : zforms a b x = 0 ↔ e (zforms a b x) = 0 := by
    rw [← map_zero e, e.injective.eq_iff]
  rw [he, Prod.ext_iff]
  simp only [zforms, map_mul, map_one, map_add, map_natCast, Prod.fst_mul,
    Prod.snd_mul, Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one,
    Prod.fst_natCast, Prod.snd_natCast, Prod.fst_zero, Prod.snd_zero]

private theorem linear_root {K : Type*} [Field K] (A B : K) (hA : A ≠ 0) :
    ∃ u : K, ∀ x : K, A * x + B = 0 ↔ x = u := by
  refine ⟨-B / A, fun x => ?_⟩
  rw [eq_div_iff hA, mul_comm x A]
  constructor <;> intro hx <;> linear_combination hx

private theorem residues_prime (a b p : ℕ) [NeZero p] (hp : Nat.Prime p)
    (hg : ¬ p ∣ 6*a*b*(b+1)) : (residues a b p).card = 3 := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hprod : ((6 * a * b * (b + 1) : ℕ) : ZMod p) ≠ 0 :=
    fun h => hg ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hprod
  have ha : (a : ZMod p) ≠ 0 := by
    intro h
    exact hprod (by rw [h, mul_zero, zero_mul, zero_mul])
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    exact hprod (by rw [h, mul_zero, zero_mul])
  have hb1 : (b : ZMod p) + 1 ≠ 0 := by
    intro h
    exact hprod (by rw [h, mul_zero])
  obtain ⟨u, hu⟩ := linear_root (a : ZMod p) 1 ha
  obtain ⟨v, hv'⟩ := linear_root ((b : ZMod p) * a) ((b : ZMod p) + 1) (mul_ne_zero hb ha)
  have hv (x : ZMod p) : (b : ZMod p) * ((a : ZMod p) * x + 1) + 1 = 0 ↔ x = v := by
    rw [mul_add, mul_one, ← mul_assoc, add_assoc, hv' x]
  have h0u : (0 : ZMod p) ≠ u := by
    intro he
    have hz := (hu 0).mpr he
    rw [mul_zero, zero_add] at hz
    exact one_ne_zero hz
  have h0v : (0 : ZMod p) ≠ v := by
    intro he
    have hz := (hv 0).mpr he
    rw [mul_zero, zero_add, mul_one] at hz
    exact hb1 hz
  have huv : u ≠ v := by
    intro he
    have hz := (hv u).mpr he
    rw [(hu u).mpr rfl, mul_zero, zero_add] at hz
    exact one_ne_zero hz
  have hr : residues a b p = {0, u, v} := by
    ext x
    rw [mem_residues]
    simp only [zforms, mul_eq_zero, hu, hv, Finset.mem_insert, Finset.mem_singleton,
      or_assoc]
  have h0 : (0 : ZMod p) ∉ ({u, v} : Finset (ZMod p)) := by simp [h0u, h0v]
  have huv' : u ∉ ({v} : Finset (ZMod p)) := by simp [huv]
  rw [hr, Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem huv',
    Finset.card_singleton]

theorem root_count (a b : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ 6*a*b*(b+1)) :
    ((Finset.range (∏ p ∈ s, p)).filter
      (fun t => (∏ p ∈ s, p) ∣ forms a b t)).card = 3 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have ht : ∀ q ∈ s, Nat.Prime q ∧ ¬ q ∣ 6*a*b*(b+1) :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    letI : NeZero p := ⟨hp.1.ne_zero⟩
    have hpos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (ht q hq).1.pos
    letI : NeZero (∏ q ∈ s, q) := ⟨hpos.ne'⟩
    have hc : Nat.Coprime p (∏ q ∈ s, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hp.1 (ht q hq).1).mpr
      intro he
      subst q
      exact hps hq
    rw [Finset.prod_insert hps, Finset.card_insert_of_notMem hps, count_mod,
      residues_mul a b p _ hc, residues_prime a b p hp.1 hp.2,
      ← count_mod, ih ht, pow_succ, Nat.mul_comm 3]

theorem root_density (a b : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ 6*a*b*(b+1)) :
    (((Finset.range (∏ p ∈ s, p)).filter
      (fun t => (∏ p ∈ s, p) ∣ forms a b t)).card : ℝ) /
      (((∏ p ∈ s, p) : ℕ) : ℝ) = ∏ p ∈ s, (3 : ℝ) / (p : ℝ) := by
  rw [root_count a b s hs, Finset.prod_div_distrib, Finset.prod_const,
    Nat.cast_prod, Nat.cast_pow] <;> norm_num

end FrontierPrime.TW
end
