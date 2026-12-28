import Mathlib

/-!
# Consecutive power sums for finite Satake tuples

The finite difference lemmas below adapt @winsid96's work in PR 359020,
lefttosolve2/open-math-agents (Apache-2.0), revision b8529b1ef5a024fe16f0f33cc27ad62156a10197,
reductions/wpc-generalized-ramanujan.R2.H2.R1.lean. We remove an entire fibre
at each step, count distinct expanding parameters, and allow exponential envelopes.
The comparison with arxiv-1812.05203 requires only product of radii one.
-/
noncomputable section
namespace SatakeBlocks
open Finset
open scoped Classical

/-- One finite difference removes any chosen frequency. -/
private lemma cancel_term {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℂ) (w : ℂ → ℂ)
    (i : Fin n) (m : ℕ) :
    (∑ j ∈ s.filter (fun j => z j ≠ z i), (w (z j)*(z j-z i)) * z j^m) =
      (∑ j ∈ s, w (z j)*z j^(m+1)) - z i * ∑ j ∈ s, w (z j)*z j^m := by
  rw [mul_sum,← sum_sub_distrib]
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  split_ifs with h
  · ring
  · rw [not_ne_iff.mp h]
    ring

/-- If a nonvanishing term grows, every late block with as many entries
as distinct bases contains a large power sum. Repetitions are allowed. -/
theorem large_block {n : ℕ} (z : Fin n → ℂ) (a : Fin n) (ha : 1 < ‖z a‖)
    (s : Finset (Fin n)) (hs : a ∈ s) (w : ℂ → ℂ) (hw : w (z a) ≠ 0) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, ∃ j < (s.image z).card, C < ‖∑ i ∈ s, w (z i)*z i^(m+j)‖ := by
  induction s using Finset.strongInductionOn generalizing w C with
  | _ s ih =>
    by_cases all : ∀ i ∈ s, z i = z a
    · let b : ℂ := s.card * w (z a)
      have hb : 0 < ‖b‖ := by
        have hpos := card_pos.mpr ⟨a,hs⟩
        exact norm_pos_iff.mpr (mul_ne_zero (by exact_mod_cast hpos.ne') hw)
      obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (C / ‖b‖) ha
      refine ⟨M,fun m hm => ⟨0,card_pos.mpr ⟨z a,mem_image_of_mem z hs⟩,?_⟩⟩
      have he : (∑ i ∈ s, w (z i)*z i^(m+0)) = b * z a^m := by
        calc
          _ = ∑ _i ∈ s, w (z a)*z a^m := sum_congr rfl fun i hi => by rw [all i hi,Nat.add_zero]
          _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc]
      rw [he,norm_mul,norm_pow,mul_comm]
      exact (div_lt_iff₀ hb).mp (hM.trans_le (pow_le_pow_right₀ ha.le hm))
    push Not at all
    obtain ⟨i,hi,diff⟩ := all
    let t := s.filter (fun j => z j ≠ z i)
    have hsub : t ⊂ s := ⟨filter_subset _ _, fun h => (mem_filter.mp (h hi)).2 rfl⟩
    have him : t.image z ⊂ s.image z := by
      refine ⟨image_mono z hsub.1, fun h => ?_⟩
      obtain ⟨j,hj,e⟩ := mem_image.mp (h (mem_image_of_mem z hi))
      exact (mem_filter.mp hj).2 e
    obtain ⟨M,hM⟩ := ih t hsub (mem_filter.mpr ⟨hs,diff.symm⟩)
      (fun x => w x*(x-z i)) (mul_ne_zero hw (sub_ne_zero.mpr diff.symm))
      (C + ‖z i‖*C)
    refine ⟨M,?_⟩
    intro m hm
    obtain ⟨j,hj,large⟩ := hM m hm
    have hc := card_lt_card him
    rw [cancel_term s z w i (m+j)] at large
    by_contra! h
    have bound := norm_sub_le (∑ k ∈ s, w (z k)*z k^(m+j+1))
      (z i * ∑ k ∈ s, w (z k)*z k^(m+j))
    rw [norm_mul,Nat.add_assoc m j 1] at bound
    have u := bound.trans (add_le_add (h (j+1) (by omega))
      (mul_le_mul_of_nonneg_left (h j (by omega)) (norm_nonneg _)))
    rw [Nat.add_assoc m j 1] at large
    exact large.not_ge u

lemma half_card {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i, ‖z i‖ * ‖z (σ i)‖ = 1) :
    #{i | 1 < ‖z i‖} ≤ n/2 := by
  let s := univ.filter (fun i => 1 < ‖z i‖)
  have dis : Disjoint s (s.image σ) := by
    apply disjoint_left.mpr
    intro i hi him
    obtain ⟨k,hk,rfl⟩ := mem_image.mp him
    have u : 1 < ‖z k‖ := (mem_filter.mp hk).2
    have v : 1 < ‖z (σ k)‖ := (mem_filter.mp hi).2
    exact (ne_of_gt (one_lt_mul_of_lt_of_le u v.le)) (h k)
  have card : (s ∪ s.image σ).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (s ∪ s.image σ)
  rw [card_union_of_disjoint dis,card_image_of_injective _ σ.injective] at card
  change s.card ≤ n/2
  omega

/-- All nonexpanding terms combined cost at most their number. -/
lemma trace_correction {n : ℕ} (z : Fin n → ℂ) (m : ℕ) :
    ‖∑ i ∈ univ.filter (fun i => 1 < ‖z i‖), z i^m‖ ≤
      ‖∑ i, z i^m‖ + n := by
  let s := univ.filter (fun i => 1 < ‖z i‖)
  have small : ‖∑ i ∈ sᶜ, z i^m‖ ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ i ∈ sᶜ, ‖z i^m‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ sᶜ, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        have u : ‖z i‖ ≤ 1 := le_of_not_gt fun g =>
          (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,g⟩)
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) u
      _ ≤ n := by
        simpa using (show ((sᶜ.card : ℕ) : ℝ) ≤ (n : ℝ) by
          exact_mod_cast (card_le_univ sᶜ).trans_eq (Fintype.card_fin _))
  have eq : (∑ i ∈ s, z i^m) = (∑ i, z i^m) - ∑ i ∈ sᶜ, z i^m :=
    eq_sub_of_add_eq (sum_add_sum_compl s _)
  change ‖∑ i ∈ s, z i^m‖ ≤ _
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl small)


variable {n : ℕ}

def tracePower (z : Fin n → ℂ) (k : ℕ) := ∑ i, z i ^ k

def blockBound (z : Fin n → ℂ) (R : ℝ) (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    ∀ j : ℕ, j < d → ‖tracePower z (k+j)‖ ≤ C * R^(k+j)

def subexpBlocks (z : Fin n → ℂ) (d : ℕ) : Prop :=
  ∀ R : ℝ, 1 < R → blockBound z R d

def distinctAbove (z : Fin n → ℂ) (R : ℝ) : ℕ :=
  ((univ.filter (fun i => R < ‖z i‖)).image z).card

/-- The nonexpanding terms give a uniformly bounded error after scaling. -/
private theorem escape (z : Fin n → ℂ) (a : Fin n) (ha : 1 < ‖z a‖) (C : ℝ) :
    ∃ M : ℕ, ∀ k ≥ M, ∃ j < distinctAbove z 1, C < ‖tracePower z (k+j)‖ := by
  let s := univ.filter (fun i => 1 < ‖z i‖)
  obtain ⟨M,h⟩ := large_block z a ha s (mem_filter.mpr ⟨mem_univ _,ha⟩)
    (fun _ => 1) one_ne_zero (C+n)
  refine ⟨M, fun k hk => ?_⟩
  obtain ⟨j,hj,hlarge⟩ := h k hk
  simp only [one_mul] at hlarge
  exact ⟨j,hj,lt_of_add_lt_add_right (hlarge.trans_le (trace_correction z (k+j)))⟩

/-- Detect any radius above R using just the distinct values exceeding R. -/
theorem radius_iff (z : Fin n → ℂ) {R : ℝ} (hR : 0 < R) {d : ℕ}
    (hd : distinctAbove z R ≤ d) :
    blockBound z R d ↔ ∀ i, ‖z i‖ ≤ R := by
  constructor
  · rintro ⟨C,hC⟩ a
    by_contra! ha
    let u : Fin n → ℂ := fun i => z i / (R : ℂ)
    have norm_u (i : Fin n) : ‖u i‖ = ‖z i‖ / R := by
      simp [u, abs_of_pos hR]
    have big (i : Fin n) : 1 < ‖u i‖ ↔ R < ‖z i‖ := by
      rw [norm_u, one_lt_div hR]
    have hcard : distinctAbove u 1 ≤ d := by
      unfold distinctAbove at *
      simp_rw [big]
      let s := univ.filter (fun i => R < ‖z i‖)
      have e : s.image u = (s.image z).image (fun x => x / (R : ℂ)) := by
        rw [image_image]
        rfl
      change (s.image u).card ≤ d
      rw [e]
      exact card_image_le.trans hd
    obtain ⟨M,hM⟩ := escape u a ((big a).mpr ha) C
    obtain ⟨k,hk,hb⟩ := hC M
    obtain ⟨j,hj,hg⟩ := hM k hk
    have e : tracePower u (k+j) = tracePower z (k+j) / (R : ℂ)^(k+j) := by
      simp only [tracePower, u, div_pow, Finset.sum_div]
    rw [e, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      lt_div_iff₀ (pow_pos hR _)] at hg
    exact hg.not_ge (hb j (hj.trans_le hcard))
  · intro h
    refine ⟨n, fun N => ⟨N,le_rfl,fun j _ => ?_⟩⟩
    calc
      ‖tracePower z (N+j)‖ ≤ ∑ i, ‖z i ^ (N+j)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin n, R^(N+j) := sum_le_sum fun i _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (h i) _
      _ = _ := by simp


private theorem above_mono (z : Fin n → ℂ) {R : ℝ} (hR : 1 ≤ R) :
    distinctAbove z R ≤ (univ.filter (fun i => 1 < ‖z i‖)).card := by
  apply card_image_le.trans
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,hR.trans_lt (mem_filter.mp hi).2⟩

private theorem unit_card (z : Fin n → ℂ) (hp : (∏ i, ‖z i‖) = 1) :
    (univ.filter (fun i => 1 < ‖z i‖)).card ≤ n-1 := by
  by_cases hn : n = 0
  · subst n
    simp
  have : NeZero n := ⟨hn⟩
  have hsub : univ.filter (fun i => 1 < ‖z i‖) ⊂ (univ : Finset (Fin n)) := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    have hg : (∏ _i : Fin n, (1 : ℝ)) < ∏ i, ‖z i‖ :=
      prod_lt_prod_of_nonempty (fun _ _ => one_pos)
        (fun i hi => (mem_filter.mp (h hi)).2) univ_nonempty
    simp [hp] at hg
  have hh := card_lt_card hsub
  rw [card_univ, Fintype.card_fin] at hh
  omega

private theorem subexp_iff (z : Fin n → ℂ) {d : ℕ}
    (hd : (univ.filter (fun i => 1 < ‖z i‖)).card ≤ d) :
    subexpBlocks z d ↔ ∀ i, ‖z i‖ ≤ 1 := by
  have iffR (R : ℝ) (hR : 1 < R) :=
    radius_iff z (zero_lt_one.trans hR) ((above_mono z hR.le).trans hd)
  constructor
  · intro h i
    by_contra! hbig
    obtain ⟨R,hR,hr⟩ := exists_between hbig
    exact hr.not_ge ((iffR R hR).mp (h R hR) i)
  · intro h R hr
    exact (iffR R hr).mpr (fun i => (h i).trans hr.le)

private theorem eq_of_unit (z : Fin n → ℂ) (hp : (∏ i, ‖z i‖) = 1)
    (h : ∀ i, ‖z i‖ ≤ 1) : ∀ i, ‖z i‖ = 1 := by
  intro i
  have hrest := prod_le_one (s := univ.erase i) (fun j _ => norm_nonneg (z j)) (fun j _ => h j)
  exact le_antisymm (h i) (calc
    1 = ‖z i‖ * ∏ j ∈ univ.erase i, ‖z j‖ := by rw [mul_prod_erase _ (fun j => ‖z j‖) (mem_univ i),hp]
    _ ≤ ‖z i‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
    _ = _ := mul_one _)

/-- Unit product alone. This is the tuple condition of arxiv-1812.05203. -/
theorem unit_iff (z : Fin n → ℂ) (hp : (∏ i, ‖z i‖) = 1) :
    subexpBlocks z (n-1) ↔ ∀ i, ‖z i‖ = 1 :=
  (subexp_iff z (unit_card z hp)).trans ⟨eq_of_unit z hp,fun h i => (h i).le⟩

/-- Pairing radii with their reciprocals gives a shorter block. -/
theorem paired_iff (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i, ‖z i‖ * ‖z (σ i)‖ = 1) :
    subexpBlocks z (n/2) ↔ ∀ i, ‖z i‖ = 1 := by
  rw [subexp_iff z (half_card z σ hσ)]
  refine ⟨fun h i => le_antisymm (h i) ?_,fun h i => (h i).le⟩
  calc
    1 = ‖z i‖ * ‖z (σ i)‖ := (hσ i).symm
    _ ≤ ‖z i‖ * 1 := mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)
    _ = _ := mul_one _

#print axioms radius_iff
#print axioms unit_iff
#print axioms paired_iff
end SatakeBlocks
end
