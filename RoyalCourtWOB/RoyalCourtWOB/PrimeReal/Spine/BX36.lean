import RoyalCourtWOB.PrimeReal.Spine.BX35

/-!
BX36. Present H by a rational constant and a finite list of weighted
codes. Functions on H are represented by total functions on the line.
Only their values on H are compared. Separated is the finite rational
combination instance of the series estimate (61).
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section

abbrev Terms := List (ℚ × Set ℕ)

def eval (z : Set ℕ → ℝ) : Terms → ℝ
  | [] => 0
  | a :: l => (a.1 : ℝ) * z a.2 + eval z l

def coeff : Terms → ℕ → ℚ
  | [], _ => 0
  | a :: l, n => a.1 * digit a.2 n + coeff l n

def score (U : Family) : Terms → ℚ
  | [] => 0
  | a :: l => a.1 * vote U a.2 + score U l

def Separated (z : Set ℕ → ℝ) : Prop :=
  ∀ (l : Terms) (q : ℚ), eval z l = (q : ℝ) →
    ∃ N : ℕ, ∀ n ≥ N, coeff l n = 0

def InDomain (z : Set ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ (q : ℚ) (l : Terms), x = (q : ℝ) + eval z l

structure Functional (z : Set ℕ → ℝ) (f : ℝ → ℚ) : Prop where
  add : ∀ x y, InDomain z x → InDomain z y → f (x+y) = f x + f y
  scale : ∀ (t : ℚ) x, InDomain z x → f ((t : ℝ) * x) = t * f x
  one : f 1 = 0
  total : f (z Set.univ) = 1
  binary : ∀ A, f (z A) = 0 ∨ f (z A) = 1

variable {z : Set ℕ → ℝ} {U : Family} {f g : ℝ → ℚ}

def dilate (t : ℚ) : Terms → Terms
  | [] => []
  | a :: l => (t * a.1, a.2) :: dilate t l

theorem eval_append (z : Set ℕ → ℝ) (l m : Terms) :
    eval z (l ++ m) = eval z l + eval z m := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => simp [eval, ih, add_assoc]

theorem coeff_append (l m : Terms) (n : ℕ) :
    coeff (l ++ m) n = coeff l n + coeff m n := by
  induction l with
  | nil => simp [coeff]
  | cons a l ih => simp [coeff, ih, add_assoc]

theorem score_append (U : Family) (l m : Terms) :
    score U (l ++ m) = score U l + score U m := by
  induction l with
  | nil => simp [score]
  | cons a l ih => simp [score, ih, add_assoc]

theorem eval_dilate (z : Set ℕ → ℝ) (t : ℚ) (l : Terms) :
    eval z (dilate t l) = (t : ℝ) * eval z l := by
  induction l with
  | nil => simp [dilate, eval]
  | cons a l ih => simp [dilate, eval, ih, mul_add, mul_assoc]

theorem coeff_dilate (t : ℚ) (l : Terms) (n : ℕ) :
    coeff (dilate t l) n = t * coeff l n := by
  induction l with
  | nil => simp [dilate, coeff]
  | cons a l ih => simp [dilate, coeff, ih, mul_add, mul_assoc]

theorem score_dilate (U : Family) (t : ℚ) (l : Terms) :
    score U (dilate t l) = t * score U l := by
  induction l with
  | nil => simp [dilate, score]
  | cons a l ih => simp [dilate, score, ih, mul_add, mul_assoc]

theorem InDomain.rational (z : Set ℕ → ℝ) (q : ℚ) : InDomain z (q : ℝ) :=
  ⟨q, [], by simp [eval]⟩

theorem InDomain.code (z : Set ℕ → ℝ) (A : Set ℕ) : InDomain z (z A) :=
  ⟨0, [(1,A)], by simp [eval]⟩

theorem InDomain.sum (z : Set ℕ → ℝ) (l : Terms) : InDomain z (eval z l) :=
  ⟨0, l, by simp⟩

theorem InDomain.add {x y : ℝ} (hx : InDomain z x) (hy : InDomain z y) :
    InDomain z (x + y) := by
  obtain ⟨q,l,rfl⟩ := hx
  obtain ⟨r,m,rfl⟩ := hy
  refine ⟨q+r,l ++ m,?_⟩
  rw [eval_append, Rat.cast_add]
  ring

theorem InDomain.scale {x : ℝ} (hx : InDomain z x) (t : ℚ) :
    InDomain z ((t : ℝ) * x) := by
  obtain ⟨q,l,rfl⟩ := hx
  refine ⟨t*q,dilate t l,?_⟩
  rw [eval_dilate, Rat.cast_mul, mul_add]

/-- On one U-large set every bit needed for this list takes its voted
value. Only a finite intersection is used. -/
theorem coeff_agrees (hu : Ultra U) (l : Terms) :
    U {n | coeff l n = score U l} := by
  classical
  induction l with
  | nil => exact hu.up hu.top (fun _ _ => rfl)
  | cons a l ih =>
    have hd : U {n | digit a.2 n = vote U a.2} := by
      by_cases ha : U a.2
      · refine hu.up ha ?_
        intro n hn
        change digit a.2 n = vote U a.2
        simp [vote, ha, digit_mem hn]
      · refine hu.up ((hu.dichotomy a.2).resolve_left ha) ?_
        intro n hn
        change n ∉ a.2 at hn
        change digit a.2 n = vote U a.2
        simp [vote, ha, digit_notMem hn]
    refine hu.up (hu.both hd ih) ?_
    rintro n ⟨hn,ht⟩
    change digit a.2 n = vote U a.2 at hn
    change coeff l n = score U l at ht
    change coeff (a :: l) n = score U (a :: l)
    rw [coeff, score, hn, ht]

theorem score_rational (hs : Separated z) (hu : Ultra U) (hf : Free U)
    {l : Terms} {q : ℚ} (h : eval z l = (q : ℝ)) : score U l = 0 := by
  obtain ⟨N,hN⟩ := hs l q h
  by_contra hn
  refine hf _ (coeff_agrees hu l) ?_
  apply (Set.finite_Iio N).subset
  intro n he
  change coeff l n = score U l at he
  exact lt_of_not_ge (fun hle => hn (he.symm.trans (hN n hle)))

theorem score_independent (hs : Separated z) (hu : Ultra U) (hf : Free U)
    {q r : ℚ} {l m : Terms} (he : (q : ℝ) + eval z l = (r : ℝ) + eval z m) :
    score U l = score U m := by
  have h : eval z (l ++ dilate (-1) m) = ((r-q : ℚ) : ℝ) := by
    rw [eval_append, eval_dilate]
    push_cast
    linarith
  have hv := score_rational hs hu hf h
  rw [score_append, score_dilate] at hv
  linarith

/-- Select the unique score on the domain and use zero elsewhere. -/
def liftVote (z : Set ℕ → ℝ) (U : Family) (x : ℝ) : ℚ := by
  classical
  exact if h : ∃ v : ℚ, ∃ (q : ℚ) (l : Terms), x = (q : ℝ) + eval z l ∧ score U l = v
    then Classical.choose h else 0

theorem liftVote_eval (hs : Separated z) (hu : Ultra U) (hf : Free U)
    (q : ℚ) (l : Terms) : liftVote z U ((q : ℝ) + eval z l) = score U l := by
  classical
  have h : ∃ v : ℚ, ∃ (r : ℚ) (m : Terms),
      (q : ℝ) + eval z l = (r : ℝ) + eval z m ∧ score U m = v :=
    ⟨score U l,q,l,rfl,rfl⟩
  rw [liftVote, dif_pos h]
  obtain ⟨r,m,he,hv⟩ := Classical.choose_spec h
  exact hv.symm.trans (score_independent hs hu hf he.symm)

theorem liftVote_code (hs : Separated z) (hu : Ultra U) (hf : Free U) (A : Set ℕ) :
    liftVote z U (z A) = vote U A := by
  simpa [eval, score] using liftVote_eval hs hu hf 0 [(1,A)]

theorem BX36_forward (hs : Separated z) (hu : Ultra U) (hf : Free U) :
    Functional z (liftVote z U) where
  add := by
    rintro x y ⟨q,l,rfl⟩ ⟨r,m,rfl⟩
    have he : (q : ℝ) + eval z l + ((r : ℝ) + eval z m) =
        ((q+r : ℚ) : ℝ) + eval z (l ++ m) := by
      rw [eval_append, Rat.cast_add]
      ring
    rw [he, liftVote_eval hs hu hf, liftVote_eval hs hu hf q l,
      liftVote_eval hs hu hf r m, score_append]
  scale := by
    rintro t x ⟨q,l,rfl⟩
    have he : (t : ℝ) * ((q : ℝ) + eval z l) =
        ((t*q : ℚ) : ℝ) + eval z (dilate t l) := by
      rw [eval_dilate, Rat.cast_mul, mul_add]
    rw [he, liftVote_eval hs hu hf, liftVote_eval hs hu hf q l, score_dilate]
  one := by simpa [eval, score] using liftVote_eval hs hu hf 1 []
  total := by
    rw [liftVote_code hs hu hf]
    exact (vote_one_iff _ _).mpr hu.top
  binary := by
    intro A
    rw [liftVote_code hs hu hf]
    by_cases h : U A <;> simp [vote, h]

theorem BX36_decode (hs : Separated z) (hu : Ultra U) (hf : Free U) :
    Decodes z (liftVote z U) = U := by
  funext A
  apply propext
  change liftVote z U (z A) = 1 ↔ U A
  rw [liftVote_code hs hu hf]
  exact vote_one_iff _ _

theorem Functional.rational (h : Functional z f) (q : ℚ) : f (q : ℝ) = 0 := by
  have h1 : InDomain z 1 := by simpa using InDomain.rational z 1
  simpa [h.one] using h.scale q 1 h1

theorem Functional.normalized (h : Functional z f) : Normalized z f := by
  refine ⟨h.total,h.binary,?_⟩
  rintro x ⟨A,rfl⟩ y ⟨B,rfl⟩ _
  exact h.add _ _ (InDomain.code z A) (InDomain.code z B)

theorem Functional.code (h : Functional z f) (A : Set ℕ) :
    f (z A) = vote (Decodes z f) A := by
  rcases h.binary A with hA | hA <;> simp [vote, Decodes, hA]

theorem Functional.presentation (h : Functional z f) (q : ℚ) (l : Terms) :
    f ((q : ℝ) + eval z l) = score (Decodes z f) l := by
  rw [h.add _ _ (InDomain.rational z q) (InDomain.sum z l), h.rational, zero_add]
  induction l with
  | nil => simpa [eval, score] using h.rational 0
  | cons a l ih =>
    rw [eval, score, h.add _ _ ((InDomain.code z a.2).scale a.1) (InDomain.sum z l),
      h.scale a.1 _ (InDomain.code z a.2), h.code a.2, ih]

theorem BX36_reverse (hz : BinaryCode z)
    (hr : ∀ n : ℕ, ∃ q : ℚ, z {n} = (q : ℝ)) (h : Functional z f) :
    Ultra (Decodes z f) ∧ Free (Decodes z f) := by
  have hu := BX35_toUltra hz h.normalized
  refine ⟨hu, ?_⟩
  have tails : ∀ k : ℕ, Decodes z f (Set.Ici k) := by
    intro k
    induction k with
    | zero => exact hu.up hu.top (fun n _ => Nat.zero_le n)
    | succ k ih =>
      have hn : ¬ Decodes z f {k} := by
        obtain ⟨q,hq⟩ := hr k
        change ¬ f (z {k}) = 1
        rw [hq, h.rational]
        exact zero_ne_one
      refine hu.up (hu.both ih ((hu.dichotomy {k}).resolve_left hn)) ?_
      rintro n ⟨hle,hne⟩
      change k ≤ n at hle
      change n ≠ k at hne
      change k + 1 ≤ n
      omega
  intro s hs hfin
  obtain ⟨k,hk⟩ := hfin.bddAbove
  refine hu.bottom (hu.up (hu.both hs (tails (k+1))) ?_)
  rintro n ⟨hn,hle⟩
  exact (Nat.not_succ_le_self k (le_trans hle (hk hn))).elim

theorem BX36_unique (h : Functional z f) (k : Functional z g)
    (he : Decodes z f = Decodes z g) :
    Set.EqOn f g {x | InDomain z x} := by
  intro x hx
  change InDomain z x at hx
  obtain ⟨q,l,rfl⟩ := hx
  rw [h.presentation q l, k.presentation q l, he]

theorem BX36_recover (hs : Separated z) (hz : BinaryCode z)
    (hr : ∀ n : ℕ, ∃ q : ℚ, z {n} = (q : ℝ)) (h : Functional z f) :
    Set.EqOn (liftVote z (Decodes z f)) f {x | InDomain z x} := by
  obtain ⟨hu,hf⟩ := BX36_reverse hz hr h
  exact BX36_unique (BX36_forward hs hu hf) h (BX36_decode hs hu hf)

/-- Inverse correspondence with uniqueness on H. Values off H play no role. -/
theorem BX36 (hs : Separated z) (hz : BinaryCode z)
    (hr : ∀ n : ℕ, ∃ q : ℚ, z {n} = (q : ℝ)) (U : Family) :
    Ultra U ∧ Free U ↔
      ∃ f, Functional z f ∧ Decodes z f = U ∧
        ∀ g, Functional z g → Decodes z g = U → Set.EqOn f g {x | InDomain z x} := by
  constructor
  · rintro ⟨hu,hf⟩
    have h := BX36_forward hs hu hf
    have hd := BX36_decode hs hu hf
    exact ⟨_,h,hd,fun _ hg he => BX36_unique h hg (hd.trans he.symm)⟩
  · rintro ⟨f,h,hd,_⟩
    rw [← hd]
    exact BX36_reverse hz hr h

end
end RoyalCourtWOB.PrimeReal
