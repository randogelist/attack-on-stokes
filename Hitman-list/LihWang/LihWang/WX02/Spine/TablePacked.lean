import LihWang.WX02.Spine.WordTables

/-!
Pack 40 signed integer coefficients by Horner evaluation. The base is
strictly more than twice the absolute bound for each coordinate. Thus
there is no ambiguity from a carry, even for a negative coefficient.
The check uses integer operations only. Its correctness is proved here.
-/

noncomputable section
namespace LihWang.WX02.SixReplay.Packed

def radix : ℤ := 10^50

private def horner : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, v => v 0 + radix * horner n (fun i => v (i+1))

def pack (v : ℕ → ℤ) : ℤ := horner 40 v

private theorem tail_eq {a b u v : ℤ}
    (hu : |u| ≤ 10^40) (hv : |v| ≤ 10^40)
    (he : u + radix * a = v + radix * b) : a = b := by
  rw [abs_le] at hu hv
  norm_num [radix] at hu hv he
  rcases lt_trichotomy a b with h | h | h
  · have hs : a + 1 ≤ b := by omega
    linarith only [hu.2, hv.1, he, hs]
  · exact h
  · have hs : b + 1 ≤ a := by omega
    linarith only [hu.1, hv.2, he, hs]

private theorem horner_inj (n : ℕ) (u v : ℕ → ℤ)
    (hu : ∀ i, i < n → |u i| ≤ 10^40)
    (hv : ∀ i, i < n → |v i| ≤ 10^40)
    (he : horner n u = horner n v) :
    ∀ i, i < n → u i = v i := by
  induction n generalizing u v with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    change u 0 + radix * horner n (fun i => u (i+1)) =
      v 0 + radix * horner n (fun i => v (i+1)) at he
    have ht := tail_eq (hu 0 (Nat.succ_pos n)) (hv 0 (Nat.succ_pos n)) he
    intro i hi
    cases i with
    | zero =>
      rw [ht] at he
      exact add_right_cancel he
    | succ i =>
      exact ih (fun j => u (j+1)) (fun j => v (j+1))
        (fun j hj => hu (j+1) (by omega)) (fun j hj => hv (j+1) (by omega))
        ht i (by omega)

private theorem horner_zero (n : ℕ) : horner n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [horner, ih, mul_zero, add_zero]

private theorem horner_linear (n : ℕ) (u v : ℕ → ℤ) (c : ℤ) :
    horner n (fun i => c * u i + v i) = c * horner n u + horner n v := by
  induction n generalizing u v with
  | zero => simp [horner]
  | succ n ih =>
    have ht : horner n (fun i => c * u (i+1) + v (i+1)) =
        c * horner n (fun i => u (i+1)) + horner n (fun i => v (i+1)) :=
      ih (fun i => u (i+1)) (fun i => v (i+1))
    simp only [horner]
    rw [ht]
    ring

private theorem evaluate_linear (B : Fin 40 → ℝ) (u v : ℕ → ℤ) (c : ℤ) :
    evaluate B (fun i => c * u i + v i) =
      (c : ℝ) * evaluate B u + evaluate B v := by
  unfold evaluate
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [Int.cast_add, Int.cast_mul, add_mul, mul_assoc]

private def vec (get : List ℕ → ℕ → ℤ) (f : Form) (i : ℕ) : ℤ :=
  (f.map fun a => a.1 * get a.2 i).sum

def weight (f : Form) : ℤ := (f.map fun a => |a.1|).sum

def codeSum (f : Form) (code : List ℕ → ℤ) : ℤ :=
  (f.map fun a => a.1 * code a.2).sum

/-- A single packed equality replaces 40 evaluations of the expanded form.
The two magnitude tests ensure uniqueness of the signed digits. -/
def test (f : Form) (v : ℕ → ℤ) (code : List ℕ → ℤ)
    (valid : List ℕ → Bool) : Bool :=
  (f.all fun a => valid a.2) &&
    (decide (codeSum f code = pack v) &&
      (decide (weight f ≤ 10^25) &&
        (List.range 40).all fun i => decide (|v i| ≤ 10^40)))

private theorem collect (B : Fin 40 → ℝ) (L : WordValues)
    (get : List ℕ → ℕ → ℤ) (code : List ℕ → ℤ) (valid : List ℕ → Bool)
    (hg : ∀ e, valid e = true →
      L e = evaluate B (get e) ∧ code e = pack (get e) ∧
        ∀ i, i < 40 → |get e i| ≤ 10^15)
    (f : Form) (hf : (f.all fun a => valid a.2) = true) :
    assess L f = evaluate B (vec get f) ∧
      codeSum f code = pack (vec get f) ∧
        ∀ i, i < 40 → |vec get f i| ≤ weight f * 10^15 := by
  induction f with
  | nil =>
    have hv : vec get [] = fun _ => 0 := by funext i; simp [vec]
    rw [hv]
    refine ⟨?_, ?_, ?_⟩
    · simp [assess, evaluate]
    · simp [codeSum, pack, horner_zero]
    · intro i _
      simp [weight]
  | cons a f ih =>
    have ha : valid a.2 = true := List.all_eq_true.mp hf a (by simp)
    have ht : (f.all fun b => valid b.2) = true :=
      List.all_eq_true.mpr (fun b hb => List.all_eq_true.mp hf b (List.mem_cons_of_mem _ hb))
    obtain ⟨hl, hc, hb⟩ := hg a.2 ha
    obtain ⟨hl', hc', hb'⟩ := ih ht
    have hv : vec get (a::f) = fun i => a.1 * get a.2 i + vec get f i := by
      funext i
      simp [vec]
    have hw : weight (a::f) = |a.1| + weight f := by simp [weight]
    have hs : codeSum (a::f) code = a.1 * code a.2 + codeSum f code := by simp [codeSum]
    rw [hv]
    refine ⟨?_, ?_, ?_⟩
    · rw [assess_cons, hl, hl', evaluate_linear]
    · rw [hs, hc, hc']
      exact (horner_linear 40 (get a.2) (vec get f) a.1).symm
    · intro i hi
      change |a.1 * get a.2 i + vec get f i| ≤ _
      rw [hw, add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ (hb' i hi))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i hi) (abs_nonneg _)

/-- No assumption about independence of the 40 basis coordinates is needed. -/
theorem sound (B : Fin 40 → ℝ) (L : WordValues)
    (get : List ℕ → ℕ → ℤ) (code : List ℕ → ℤ) (valid : List ℕ → Bool)
    (hg : ∀ e, valid e = true →
      L e = evaluate B (get e) ∧ code e = pack (get e) ∧
        ∀ i, i < 40 → |get e i| ≤ 10^15)
    (f : Form) (v : ℕ → ℤ) (h : test f v code valid = true) :
    assess L f = evaluate B v := by
  simp only [test, Bool.and_eq_true] at h
  obtain ⟨hf, hc₀, hw₀, hv⟩ := h
  have hc := of_decide_eq_true hc₀
  have hw := of_decide_eq_true hw₀
  obtain ⟨ha, hp, hb⟩ := collect B L get code valid hg f hf
  have he : pack (vec get f) = pack v := hp.symm.trans hc
  have hu (i : ℕ) (hi : i < 40) : |vec get f i| ≤ 10^40 := by
    calc
      _ ≤ weight f * 10^15 := hb i hi
      _ ≤ (10 : ℤ)^25 * 10^15 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = (10 : ℤ)^40 := by norm_num
  have hv' (i : ℕ) (hi : i < 40) : |v i| ≤ 10^40 :=
    of_decide_eq_true (List.all_eq_true.mp hv i (List.mem_range.mpr hi))
  have hcoord := horner_inj 40 (vec get f) v hu hv' he
  rw [ha]
  unfold evaluate
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hcoord i.val i.isLt]

end LihWang.WX02.SixReplay.Packed
end
