import FRONTIER10C.Spine.Finite

/-!
E09. Factorial separation, interpolation, and the reduction to
coefficient extraction for one monomial at a time.
-/

set_option autoImplicit false
open scoped Classical
namespace FRONTIER10C
noncomputable section

private theorem sample_lower_bound {D k : ℕ} {S : Finset ℕ}
    (hS : ∀ i ∈ S, i < k) (f : ℕ → ℕ) (h : ∑ i ∈ S, f i ≤ D) :
    ∑ i ∈ S, f i * Nat.factorial i ≤ D * Nat.factorial (k - 1) := by
  calc
    _ ≤ ∑ i ∈ S, f i * Nat.factorial (k - 1) := by
      refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.factorial_le ?_)
      have := hS i hi
      omega
    _ ≤ _ := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ h

/-- Only the prescribed tuple f must vanish on the small indices. -/
private theorem sample_digits_on {D : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ k ≤ D, f k = 0) (S : Finset ℕ)
    (ha : ∑ i ∈ S, f i ≤ D) (hb : ∑ i ∈ S, g i ≤ D)
    (he : ∑ i ∈ S, f i * Nat.factorial i = ∑ i ∈ S, g i * Nat.factorial i) :
    ∀ i ∈ S, f i = g i := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hS ih =>
    have hk : k ∉ S := fun h => (lt_irrefl k) (hS k h)
    by_cases h : D < k
    · rw [Finset.sum_insert hk] at ha hb
      rw [Finset.sum_insert hk, Finset.sum_insert hk] at he
      have ha' : ∑ i ∈ S, f i ≤ D := by omega
      have hb' : ∑ i ∈ S, g i ≤ D := by omega
      obtain ⟨he₁, he₂⟩ := factorial_digit_unique h
        (sample_lower_bound hS f ha') (sample_lower_bound hS g hb') he
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact he₁
      · exact ih ha' hb' he₂ i hi
    · have hsmall : ∀ i ∈ insert k S, f i = 0 := by
        intro i hi
        apply hf
        rcases Finset.mem_insert.mp hi with rfl | hi
        · omega
        · have := hS i hi
          omega
      have hz : ∑ i ∈ insert k S, g i * Nat.factorial i = 0 := by
        rw [← he]
        exact Finset.sum_eq_zero fun i hi => by rw [hsmall i hi, zero_mul]
      intro i hi
      rw [hsmall i hi]
      have hle : g i * Nat.factorial i ≤ ∑ j ∈ insert k S, g j * Nat.factorial j :=
        Finset.single_le_sum (f := fun j => g j * Nat.factorial j) (fun _ _ => Nat.zero_le _) hi
      rw [hz] at hle
      exact ((Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_right
        (Nat.factorial_pos i).ne').symm

def sampleWeight (a : ℕ →₀ ℕ) : ℕ := a.sum fun k m => m * Nat.factorial k

theorem factorial_sample_unique {D : ℕ} {a b : ℕ →₀ ℕ}
    (ha : a.sum (fun _ m => m) ≤ D) (hb : b.sum (fun _ m => m) ≤ D)
    (hsmall : ∀ k ≤ D, a k = 0) (he : sampleWeight a = sampleWeight b) :
    a = b := by
  let S := a.support ∪ b.support
  have haS : a.support ⊆ S := Finset.subset_union_left
  have hbS : b.support ⊆ S := Finset.subset_union_right
  unfold sampleWeight at he
  rw [Finsupp.sum_of_support_subset a haS (fun _ m => m) (by simp)] at ha
  rw [Finsupp.sum_of_support_subset b hbS (fun _ m => m) (by simp)] at hb
  rw [Finsupp.sum_of_support_subset a haS (fun k m => m * Nat.factorial k) (by simp),
      Finsupp.sum_of_support_subset b hbS (fun k m => m * Nat.factorial k) (by simp)] at he
  apply Finsupp.ext
  intro i
  by_cases hi : i ∈ S
  · exact sample_digits_on a b hsmall S ha hb he i hi
  · have hia : i ∉ a.support := fun h => hi (haS h)
    have hib : i ∉ b.support := fun h => hi (hbS h)
    exact (Finsupp.notMem_support_iff.mp hia).trans (Finsupp.notMem_support_iff.mp hib).symm

variable {s J D n : ℕ} {w : Fin s → Path}

/-- Earlier paths can share prefixes, but any occurrence of a selected
key anywhere in the list belongs to its unique path and depth. -/
theorem selected_key_owner (hsep : Function.Injective (fun i => key (w i) n))
    {i j : Fin s} {d m : ℕ} (hd : n ≤ d) (he : key (w i) d = key (w j) m) :
    i = j ∧ d = m := by
  have hm : marker (w i) d = marker (w j) m := congrArg Nat.factorial he
  have hdm : d = m := (marker_band_iff (w i) d m).mp (by
    rw [hm]
    exact marker_bounds (w j) m)
  subst m
  refine ⟨hsep ?_, rfl⟩
  rcases lt_trichotomy (key (w i) n) (key (w j) n) with h | h | h
  · exact False.elim ((key_order_persists h hd).ne he)
  · exact h
  · exact False.elim ((key_order_persists h hd).ne he.symm)

def sampleKeys (J : ℕ) (hsep : Function.Injective (fun i => key (w i) n)) :
    Slot s J ↪ ℕ where
  toFun h := key (w h.1) (n + h.2.val)
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    obtain ⟨hij, hab⟩ := selected_key_owner hsep (i := i) (j := j)
      (d := n + a.val) (m := n + b.val) (Nat.le_add_right _ _) he
    exact Prod.ext hij (Fin.ext (Nat.add_left_cancel hab))

theorem sampleWeight_emb (hsep : Function.Injective (fun i => key (w i) n))
    (v : Slot s J →₀ ℕ) :
    sampleWeight (v.embDomain (sampleKeys J hsep)) = sampleIndex w n v := by
  unfold sampleWeight
  rw [Finsupp.sum_embDomain] <;> rfl

/-- The competing histogram b may use any factorials, even those below n
or above the chosen window. Repeated occurrences are counted in b. -/
theorem sample_no_collision (hsep : Function.Injective (fun i => key (w i) n))
    (hD : ∀ i, D < key (w i) n)
    {v : Slot s J →₀ ℕ} {b : ℕ →₀ ℕ}
    (hv : v.sum (fun _ m => m) ≤ D) (hb : b.sum (fun _ m => m) ≤ D)
    (he : sampleIndex w n v = sampleWeight b) :
    v.embDomain (sampleKeys J hsep) = b := by
  refine factorial_sample_unique (D := D) ?_ hb ?_ ?_
  · rwa [Finsupp.sum_embDomain]
  · intro k hk
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨h, rfl⟩
    exact (not_lt_of_ge hk) ((hD h.1).trans_le
      ((key_strict (w h.1)).monotone (Nat.le_add_right n h.2.val)))
  · exact (sampleWeight_emb hsep v).trans he

theorem sampleIndex_injective (hsep : Function.Injective (fun i => key (w i) n))
    (hD : ∀ i, D < key (w i) n) {v u : Slot s J →₀ ℕ}
    (hv : v.sum (fun _ m => m) ≤ D) (hu : u.sum (fun _ m => m) ≤ D)
    (he : sampleIndex w n v = sampleIndex w n u) : v = u := by
  apply Finsupp.embDomain_injective (sampleKeys J hsep)
  exact sample_no_collision (b := u.embDomain (sampleKeys J hsep))
    hsep hD hv (by rwa [Finsupp.sum_embDomain])
    (he.trans (sampleWeight_emb hsep u).symm)

open MvPolynomial

/-- The standard Vandermonde has depth rows and derivative-order columns.
The linear substitution in row therefore uses its transpose. -/
def sampleBlock (J : ℕ) (u : Path) (n : ℕ) : Matrix (Fin (J+1)) (Fin (J+1)) ℚ :=
  Matrix.vandermonde fun b : Fin (J+1) => (marker u (n + b.val) : ℚ)

theorem sampleBlock_unit (J : ℕ) (u : Path) (n : ℕ) :
    IsUnit (sampleBlock J u n).det := by
  apply isUnit_iff_ne_zero.mpr
  unfold sampleBlock
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro a b hab
  change (marker u (n + a.val) : ℚ) = (marker u (n + b.val) : ℚ) at hab
  have he : marker u (n + a.val) = marker u (n + b.val) := Nat.cast_injective hab
  exact Fin.ext (Nat.add_left_cancel ((marker_strict u).injective he))

def inverseRow (w : Fin s → Path) (n : ℕ) (h : Slot s J) :
    MvPolynomial (Slot s J) ℚ :=
  ∑ a : Fin (J+1), C ((sampleBlock J (w h.1) n)⁻¹ a h.2) * X (h.1,a)

theorem row_inverse (w : Fin s → Path) (n : ℕ) (h : Slot s J) :
    aeval (inverseRow w n) (row w n h) = X h := by
  obtain ⟨i, a⟩ := h
  let V := sampleBlock J (w i) n
  have hV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (sampleBlock_unit J (w i) n)
  have he (c : Fin (J+1)) : (∑ b, V⁻¹ c b * V b a) = if c = a then 1 else 0 := by
    rw [← Matrix.mul_apply, hV, Matrix.one_apply]
  have hstep (b c : Fin (J+1)) :
      C (V b a) * (C (V⁻¹ c b) * X (i,c)) =
        (C (V⁻¹ c b * V b a) * X (i,c) : MvPolynomial (Slot s J) ℚ) := by
    rw [← mul_assoc, ← map_mul, mul_comm (V b a)]
  change aeval (inverseRow w n)
    (∑ b : Fin (J+1), C (V b a) * X (i,b)) = X (i,a)
  simp only [map_sum, map_mul, aeval_C, aeval_X]
  change (∑ b : Fin (J+1), C (V b a) *
    ∑ c : Fin (J+1), C (V⁻¹ c b) * X (i,c)) = (X (i,a) : MvPolynomial (Slot s J) ℚ)
  simp_rw [Finset.mul_sum, hstep]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, he]
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl, map_one, one_mul]
  · intro c _ hca
    rw [if_neg hca, map_zero, zero_mul]
  · intro ha
    exact False.elim (ha (Finset.mem_univ _))

theorem row_left_inverse (w : Fin s → Path) (n : ℕ)
    (P : MvPolynomial (Slot s J) ℚ) :
    aeval (inverseRow w n) (aeval (row w n) P) = P := by
  rw [comp_aeval_apply]
  simp only [row_inverse, aeval_X_left_apply]

theorem row_totalDegree_le (w : Fin s → Path) (n : ℕ) (u : Slot s J) :
    (row w n u).totalDegree ≤ 1 := by
  unfold row
  apply totalDegree_finsetSum_le
  intro b _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, totalDegree_X, zero_add, le_refl]

private theorem sampling_degree_bound {ι : Type} (L : Slot s J → MvPolynomial ι ℚ)
    (hL : ∀ i, (L i).totalDegree ≤ 1)
    (P : MvPolynomial (Slot s J) ℚ) (hP : P.totalDegree ≤ D) :
    (aeval L P).totalDegree ≤ D := by
  rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [monomial_eq, map_mul, aeval_C]
  refine (totalDegree_mul _ _).trans ?_
  change (C (coeff v P) : MvPolynomial ι ℚ).totalDegree +
    (aeval L (v.prod fun i m => (X i : MvPolynomial (Slot s J) ℚ) ^ m)).totalDegree ≤ D
  rw [totalDegree_C, zero_add]
  simp only [Finsupp.prod, map_prod, map_pow, aeval_X]
  refine (totalDegree_finsetProd _ _).trans
    (le_trans ?_ ((le_totalDegree hv).trans hP))
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  exact (Nat.mul_le_mul_left _ (hL i)).trans_eq (Nat.mul_one _)

theorem sample_totalDegree_le (w : Fin s → Path) (n : ℕ)
    (P : MvPolynomial (Slot s J) ℚ) (hP : P.totalDegree ≤ D) :
    (aeval (row w n) P).totalDegree ≤ D :=
  sampling_degree_bound (row w n) (row_totalDegree_le w n) P hP

def SampleFormula (w : Fin s → Path) (n D : ℕ) (P : MvPolynomial (Slot s J) ℚ) : Prop :=
  ∀ v : Slot s J →₀ ℕ, v.sum (fun _ m => m) ≤ D →
    sample w n P v = coeff v (aeval (row w n) P)

theorem sample_recovery {P Q : MvPolynomial (Slot s J) ℚ}
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D)
    (hP' : SampleFormula w n D P) (hQ' : SampleFormula w n D Q)
    (he : ∀ v : Slot s J →₀ ℕ, v.sum (fun _ m => m) ≤ D →
      sample w n P v = sample w n Q v) : P = Q := by
  have h : aeval (row w n) P = aeval (row w n) Q := by
    apply MvPolynomial.ext
    intro v
    by_cases hv : v.sum (fun _ m => m) ≤ D
    · exact (hP' v hv).symm.trans ((he v hv).trans (hQ' v hv))
    · have hlt := lt_of_not_ge hv
      rw [coeff_eq_zero_of_totalDegree_lt (d := v) ((sample_totalDegree_le w n P hP).trans_lt hlt),
          coeff_eq_zero_of_totalDegree_lt (d := v) ((sample_totalDegree_le w n Q hQ).trans_lt hlt)]
  exact (row_left_inverse w n P).symm.trans
    ((congrArg (aeval (inverseRow w n)) h).trans (row_left_inverse w n Q))

/-- Intermediate coefficient extraction restricted to individual monomials. -/
def MonomialSampling : Prop :=
  ∀ (s J D n : ℕ) (w : Fin s → Path), 1 ≤ n →
    Function.Injective (fun i => key (w i) n) → (∀ i, D < key (w i) n) →
    ∀ (u : Slot s J →₀ ℕ) (c : ℚ), u.sum (fun _ m => m) ≤ D →
      SampleFormula w n D (monomial u c)

theorem sample_formula_of_monomial_sampling (hm : MonomialSampling)
    (hn : 1 ≤ n) (hsep : Function.Injective (fun i => key (w i) n))
    (hD : ∀ i, D < key (w i) n) (P : MvPolynomial (Slot s J) ℚ)
    (hP : P.totalDegree ≤ D) : SampleFormula w n D P := by
  intro v hv
  rw [P.as_sum]
  unfold sample
  simp only [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun u hu =>
    hm s J D n w hn hsep hD u (coeff u P) ((le_totalDegree hu).trans hP) v hv

theorem E09_of_monomial_sampling (hm : MonomialSampling) : E09 := by
  intro s J D n w hn hsep hD P hP
  have h := sample_formula_of_monomial_sampling hm hn hsep hD P hP
  refine ⟨h, ?_⟩
  intro Q hQ he
  exact sample_recovery hP hQ h
    (sample_formula_of_monomial_sampling hm hn hsep hD Q hQ) he

/-- In the finite window, the indeterminate indexed by k represents
Z^(k!). Shared early markers deliberately use the same indeterminate. -/
def windowRow (w : Fin s → Path) (r : ℕ) (u : Slot s J) : MvPolynomial ℕ ℚ :=
  ∑ d ∈ Finset.range r,
    C ((marker (w u.1) (d+1) : ℚ) ^ u.2.val) * X (key (w u.1) (d+1))

theorem window_degree (w : Fin s → Path) (r : ℕ)
    (P : MvPolynomial (Slot s J) ℚ) (hP : P.totalDegree ≤ D) :
    (aeval (windowRow w r) P).totalDegree ≤ D := by
  refine sampling_degree_bound (windowRow w r) ?_ P hP
  intro i
  unfold windowRow
  apply totalDegree_finsetSum_le
  intro d _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, totalDegree_X, zero_add, le_refl]

/-- First input. Truncate each jet after depth r and collect equal powers.
No selected window, separation or degree hypothesis occurs here. -/
def WindowExpansion : Prop :=
  ∀ (s J : ℕ) (w : Fin s → Path) (u : Slot s J →₀ ℕ) (c : ℚ) (r m : ℕ),
    m ≤ r →
    let B := aeval (windowRow w r) (monomial u c)
    PowerSeries.coeff m (aeval (fun i : Slot s J => jet (w i.1, i.2.val)) (monomial u c)) =
      ∑ b ∈ B.support, if sampleWeight b = m then coeff b B else 0

/-- Second input. Extract a coefficient after setting every variable
outside the selected window to zero and relabelling the remaining ones.
This statement involves no power series or degree hypothesis. -/
def WindowRestriction : Prop :=
  ∀ (s J n r : ℕ) (w : Fin s → Path), 1 ≤ n → n + J ≤ r →
    ∀ (hsep : Function.Injective (fun i => key (w i) n))
      (u : Slot s J →₀ ℕ) (c : ℚ) (v : Slot s J →₀ ℕ),
    coeff (v.embDomain (sampleKeys J hsep)) (aeval (windowRow w r) (monomial u c)) =
      coeff v (aeval (row w n) (monomial u c))

theorem sample_window_isolation (hsep : Function.Injective (fun i => key (w i) n))
    (hD : ∀ i, D < key (w i) n) (v : Slot s J →₀ ℕ) (hv : v.sum (fun _ m => m) ≤ D)
    (B : MvPolynomial ℕ ℚ) (hB : B.totalDegree ≤ D) :
    (∑ b ∈ B.support, if sampleWeight b = sampleIndex w n v then coeff b B else 0) =
      coeff (v.embDomain (sampleKeys J hsep)) B := by
  rw [Finset.sum_eq_single (v.embDomain (sampleKeys J hsep))]
  · rw [if_pos (sampleWeight_emb hsep v)]
  · intro b hb hne
    exact if_neg fun he =>
      hne (sample_no_collision hsep hD hv ((le_totalDegree hb).trans hB) he.symm).symm
  · intro hz
    simp [MvPolynomial.notMem_support_iff.mp hz]

theorem monomial_sampling_of_window (hx : WindowExpansion) (hr : WindowRestriction) :
    MonomialSampling := by
  intro s J D n w hn hsep hD u c hu v hv
  let m := sampleIndex w n v
  let r := max m (n + J)
  let B := aeval (windowRow w r) (monomial u c)
  have hB : B.totalDegree ≤ D := window_degree w r (monomial u c)
    ((totalDegree_monomial_le u c).trans hu)
  exact (hx s J w u c r m (le_max_left _ _)).trans
    ((sample_window_isolation hsep hD v hv B hB).trans
      (hr s J n r w hn (le_max_right _ _) hsep u c v))

theorem E09_of_window (hx : WindowExpansion) (hr : WindowRestriction) : E09 :=
  E09_of_monomial_sampling (monomial_sampling_of_window hx hr)

end
end FRONTIER10C
