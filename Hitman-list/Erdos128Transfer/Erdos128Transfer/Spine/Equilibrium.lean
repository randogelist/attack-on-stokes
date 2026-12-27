import Erdos128Transfer.Spine.Rank

/-!
BX26.14. A finite price grid replaces the generic-minors argument for
the span conclusion. The input supplies one equilibrium at each grid
point. If the input certificates have small or independent support,
that property is retained at the selected point. The proof does not
assert that the same positive coefficients work at different prices.
-/

noncomputable section

open scoped BigOperators Classical

namespace Erdos128Transfer.Equilibrium

variable {V K J B C T : Type*}

private theorem combine_div {α : Type*} [Fintype α] (f : α → ℝ) (a : ℝ) :
    (∑ i, f i / a) = (∑ i, f i) / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

section Normalize

variable [Fintype K] [Fintype J]

/-- Normalize (21) and place the deficit rows among all tested rows.
    The extra rows need no coefficients. Repeated placements are allowed. -/
theorem normalize_rows {G : K → V → ℝ} {R : J → V → ℝ}
    (place : K → J) (hplace : ∀ k, R (place k) = G k)
    (weights : K → ℝ) {a : ℝ} (ha : 0 < a)
    (he : ∀ i, ∑ k, weights k * G k i = a) :
    ∃ c : J → ℝ, ∀ i, ∑ j, c j * R j i = 1 := by
  refine ⟨fun j => ∑ k, if place k = j then weights k / a else 0, ?_⟩
  intro i
  calc
    (∑ j, (∑ k, if place k = j then weights k / a else 0) * R j i) =
        ∑ k, ∑ j, (if place k = j then weights k / a else 0) * R j i := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ k, weights k * G k i / a := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_eq_single (place k)]
          · rw [if_pos rfl, hplace k]
            ring
          · intro j _ hj
            rw [if_neg (Ne.symm hj), zero_mul]
          · simp
    _ = 1 := by rw [combine_div, he i, div_self ha.ne']

/-- The equilibrium constant is positive for any probability law on
    prices strictly exceeding four times the candidate cost. -/
theorem positive_constant (weights price : K → ℝ) (q : ℝ)
    (hw : ∀ k, 0 ≤ weights k) (hm : ∑ k, weights k = 1)
    (hp : ∀ k, 4 * q < price k) :
    0 < ∑ k, weights k * (price k / 2 - 2 * q) := by
  have hex : ∃ k, 0 < weights k := by
    by_contra hn
    have hz : ∀ k, weights k = 0 := by
      intro k
      exact le_antisymm (le_of_not_gt (fun hk => hn ⟨k, hk⟩)) (hw k)
    simp [hz] at hm
  obtain ⟨k, hk⟩ := hex
  have hprice : ∀ j, 0 < price j / 2 - 2 * q := fun j => by linarith [hp j]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (hprice j).le)
    ⟨k, Finset.mem_univ _, mul_pos hk (hprice k)⟩

/-- Direct interface to the two-ray argument. The finite branch
    expansions and extremality are independent assumptions. -/
theorem sign_kernel_of_equilibrium [Fintype V] [Fintype B]
    {H : SimpleGraph V} {G : K → V → ℝ} {R : J → V → ℝ}
    {F : (V → ℝ) → ℝ} {w : V → ℝ} {q : ℝ}
    (place : K → J) (hplace : ∀ k, R (place k) = G k)
    (weights price : K → ℝ) (hw : ∀ k, 0 ≤ weights k)
    (hm : ∑ k, weights k = 1) (hp : ∀ k, 4 * q < price k)
    (he : ∀ i, ∑ k, weights k * G k i =
      ∑ k, weights k * (price k / 2 - 2 * q))
    (hpos : ∀ i, 0 < w i) (hone : ∑ i, w i = 1)
    (htie : ProfileRank.TieBreak F w q)
    (hbranch : ∀ z, ProfileRank.NullRows R z → (∑ i, z i) = 0 →
      ProfileRank.Branches B H F w z q)
    {z : V → ℝ} (hz : ProfileRank.NullRows R z) (hne : z ≠ 0) :
    ∃ i j, H.Adj i j ∧ z i * z j < 0 := by
  have ha := positive_constant weights price q hw hm hp
  exact ProfileRank.sign_kernel hpos hone
    (normalize_rows place hplace weights ha he) htie hbranch hz hne

end Normalize

section Grid

variable [Fintype K] [Fintype C] [Fintype T] [Nonempty T]

/-- Every coloring of a sufficiently large grid has a point whose
    color occurs again on each coordinate line through that point.
    If every point had a bad coordinate, erasing that coordinate would
    encode the point together with an extra free symbol. -/
theorem repeated_lines (color : (K → T) → C)
    (hsize : Fintype.card K * Fintype.card C < Fintype.card T) :
    ∃ p : K → T, ∀ k, ∃ r : K → T, color r = color p ∧
      r k ≠ p k ∧ ∀ j, j ≠ k → r j = p j := by
  by_contra hno
  have hbad : ∀ p : K → T, ∃ k : K, ∀ r : K → T,
      color r = color p → (∀ j, j ≠ k → r j = p j) → r k = p k := by
    intro p
    by_contra hn
    apply hno
    refine ⟨p, ?_⟩
    intro k
    by_contra hmissing
    apply hn
    refine ⟨k, ?_⟩
    intro r hc hr
    exact not_not.mp fun hne => hmissing ⟨r, hc, hne, hr⟩
  choose bad uniq using hbad
  let code : ((K → T) × T) → (K × C) × (K → T) :=
    fun x => ((bad x.1, color x.1), fun j => if j = bad x.1 then x.2 else x.1 j)
  have hinj : Function.Injective code := by
    rintro ⟨p, t⟩ ⟨r, u⟩ h
    change ((bad p, color p), fun j => if j = bad p then t else p j) =
      ((bad r, color r), fun j => if j = bad r then u else r j) at h
    have hk : bad p = bad r := congrArg Prod.fst (congrArg Prod.fst h)
    have hc : color p = color r := congrArg Prod.snd (congrArg Prod.fst h)
    have hf : (fun j => if j = bad p then t else p j) =
        (fun j => if j = bad r then u else r j) := congrArg Prod.snd h
    rw [← hk] at hf
    have haway : ∀ j, j ≠ bad p → r j = p j := by
      intro j hj
      simpa only [if_neg hj] using (congrFun hf j).symm
    have hk' := uniq p r hc.symm haway
    have hr : r = p := by
      funext j
      by_cases hj : j = bad p
      · rw [hj]
        exact hk'
      · exact haway j hj
    have ht : t = u := by simpa using congrFun hf (bad p)
    exact Prod.ext hr.symm ht
  have hcard := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_prod] at hcard
  have hstrict := Nat.mul_lt_mul_of_pos_left hsize
    (Fintype.card_pos : 0 < Fintype.card (K → T))
  rw [Nat.mul_comm (Fintype.card K * Fintype.card C)] at hcard
  exact (not_le_of_gt hstrict) hcard

end Grid

section Span

variable [Fintype K]

/-- The space generated by rows with nonzero coefficients. -/
def activeSpan (G : K → V → ℝ) (c : K → ℝ) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ (G '' {k | c k ≠ 0})

theorem active_row {G : K → V → ℝ} {c : K → ℝ} {k : K} (hk : c k ≠ 0) :
    G k ∈ activeSpan G c := by
  unfold activeSpan
  apply Submodule.subset_span
  exact ⟨k, hk, rfl⟩

/-- Two representations of the constant row with the same support,
    differing at just one row, force the price direction into the span.
    No continuity of the representing coefficients is needed. -/
theorem direction_mem {G G' : K → V → ℝ} {c d : K → ℝ}
    (hc : ∀ i, ∑ j, c j * G j i = 1)
    (hd : ∀ i, ∑ j, d j * G' j i = 1)
    (hs : ∀ j, d j ≠ 0 ↔ c j ≠ 0)
    (k : K) (hk : c k ≠ 0) (hoff : ∀ j, j ≠ k → G' j = G j)
    (D : V → ℝ) {a : ℝ} (ha : a ≠ 0)
    (hchange : ∀ i, G' k i = G k i + a * D i) :
    D ∈ activeSpan G c := by
  have hdk := (hs k).mpr hk
  let P := activeSpan G c
  have hsum : (∑ j, (c j - d j) • G j) ∈ P := by
    apply Submodule.sum_mem
    intro j _
    by_cases hj : c j ≠ 0
    · exact P.smul_mem _ (active_row (G := G) hj)
    · have hdz : d j = 0 := by
        by_contra hne
        exact hj ((hs j).mp hne)
      have hcz : c j = 0 := by simpa using hj
      simp only [hcz, hdz, sub_zero, zero_smul]
      exact P.zero_mem
  have hid : (∑ j, (c j - d j) • G j) = (d k * a) • D := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ j, (c j - d j) * G j i) =
          ∑ j, (d j * G' j i - d j * G j i) := by
            simp only [sub_mul, Finset.sum_sub_distrib, hc i, hd i]
      _ = d k * a * D i := by
            rw [Finset.sum_eq_single k]
            · rw [hchange i]
              ring
            · intro j _ hj
              rw [hoff j hj, sub_self]
            · simp
  rw [hid] at hsum
  have hmem := P.smul_mem (d k * a)⁻¹ hsum
  simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hdk ha), one_smul] using hmem

/-- Rows at a price vector. A row with fixed price is represented
    by a zero direction, even when the scalar grid varies. -/
def rows (base D : K → V → ℝ) (price : K → T → ℝ) (p : K → T) : K → V → ℝ :=
  fun k i => base k i + price k (p k) * D k i

/-- Finite price version of the active-span conclusion of BX26.14.
    Capping the support of c at each point caps the output support too. -/
theorem price_span [Fintype T] [Nonempty T]
    (base D : K → V → ℝ) (price : K → T → ℝ)
    (hinj : ∀ k, Function.Injective (price k))
    (hsize : Fintype.card K * Fintype.card (Finset K) < Fintype.card T)
    (c : (K → T) → K → ℝ)
    (he : ∀ p i, ∑ j, c p j * rows base D price p j i = 1) :
    ∃ p : K → T, ∀ k, c p k ≠ 0 →
      D k ∈ activeSpan (rows base D price p) (c p) := by
  let color : (K → T) → Finset K := fun p => Finset.univ.filter (fun j => c p j ≠ 0)
  obtain ⟨p, hp⟩ := repeated_lines color hsize
  refine ⟨p, ?_⟩
  intro k hk
  obtain ⟨r, hc, hne, hoff⟩ := hp k
  have hs : ∀ j, c r j ≠ 0 ↔ c p j ≠ 0 := by
    intro j
    have hj : j ∈ color r ↔ j ∈ color p := by rw [hc]
    simpa [color] using hj
  have ha : price k (r k) - price k (p k) ≠ 0 :=
    sub_ne_zero.mpr (fun heq => hne (hinj k heq))
  refine direction_mem (he p) (he r) hs k hk ?_ (D k) ha ?_
  · intro j hj
    funext i
    simp only [rows, hoff j hj]
  · intro i
    simp only [rows]
    ring

/-- All other prices at an active row belong to the same subspace. -/
theorem variants_mem {G : K → V → ℝ} {c : K → ℝ} {k : K}
    (hk : c k ≠ 0) {D : V → ℝ} (hD : D ∈ activeSpan G c) (a : ℝ) :
    G k + a • D ∈ activeSpan G c :=
  (activeSpan G c).add_mem (active_row hk) ((activeSpan G c).smul_mem a hD)

/-- Direct grid interface for unnormalized equilibria (21). The basis
    property, if needed, can be imposed separately when choosing weights. -/
theorem equilibrium_span [Fintype T] [Nonempty T]
    (base D : K → V → ℝ) (price : K → T → ℝ)
    (hinj : ∀ k, Function.Injective (price k))
    (hsize : Fintype.card K * Fintype.card (Finset K) < Fintype.card T)
    (weights : (K → T) → K → ℝ) (a : (K → T) → ℝ) (ha : ∀ p, 0 < a p)
    (he : ∀ p i, ∑ j, weights p j * rows base D price p j i = a p) :
    ∃ p : K → T, ∀ k, weights p k ≠ 0 →
      D k ∈ activeSpan (rows base D price p) (weights p) := by
  let c : (K → T) → K → ℝ := fun p j => weights p j / a p
  have hc : ∀ p i, ∑ j, c p j * rows base D price p j i = 1 := by
    intro p i
    calc
      (∑ j, c p j * rows base D price p j i) =
          ∑ j, (weights p j * rows base D price p j i) / a p := by
            apply Finset.sum_congr rfl
            intro j _
            dsimp [c]
            ring
      _ = 1 := by rw [combine_div, he p i, div_self (ha p).ne']
  obtain ⟨p, hp⟩ := price_span base D price hinj hsize c hc
  have hs : {k | c p k ≠ 0} = {k | weights p k ≠ 0} := by
    ext k
    change weights p k / a p ≠ 0 ↔ weights p k ≠ 0
    exact ⟨fun h hz => h (by rw [hz, zero_div]), fun hn => div_ne_zero hn (ha p).ne'⟩
  refine ⟨p, ?_⟩
  intro k hk
  have hmem := hp k (div_ne_zero hk (ha p).ne')
  unfold activeSpan at hmem ⊢
  rw [hs] at hmem
  exact hmem

end Span

/-- At each exact half, the slope row in the price is its indicator.
    Closed endpoint inequalities suffice for this affine identity. -/
theorem deficit_affine (S : Finset V) (b : V → ℝ) (τ : ℝ)
    (hin : ∀ i ∈ S, b i ≤ τ) (hout : ∀ i, i ∉ S → τ ≤ b i) (i : V) :
    max (τ - b i) 0 =
      (if i ∈ S then -b i else 0) + τ * (if i ∈ S then 1 else 0) := by
  by_cases h : i ∈ S
  · rw [if_pos h, if_pos h, max_eq_left (sub_nonneg.mpr (hin i h))]
    ring
  · rw [if_neg h, if_neg h, max_eq_right (sub_nonpos.mpr (hout i h))]
    ring

end Erdos128Transfer.Equilibrium
