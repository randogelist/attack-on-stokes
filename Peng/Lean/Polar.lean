import Mixed

/-! Polarization is an exact identity, including signed coefficients. -/
noncomputable section
namespace Peng.Critical
open Finset OMA.S_arxiv_2606_27606

def U (x : ℕ → ℝ) (i : ℕ) := cr i ^ 5 * x i
def diff (x : ℕ → ℝ) (i : ℕ) := U x i - U x (i+1)

theorem U_eq (x : ℕ → ℝ) (i : ℕ) :
    U x i = (i:ℝ) ^ (5/3:ℝ) * x i := by
  unfold U cr
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

def lin (N : ℕ) (w f : ℕ → ℝ) := ∑ i ∈ Icc 1 N, w i * f i

def wt (N : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :=
  lin N w (fun k => lin N w (fun l => lin N w (f k l)))

theorem lin_box (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    lin N w (fun k => box N (f k)) =
    box N (fun a b => lin N w (fun k => f k a b)) := by
  unfold lin box
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem wt_box (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => box N (f k l m)) =
    box N (fun a b => wt N w (fun k l m => f k l m a b)) := by
  simp only [wt,lin_box]

theorem wt_prod (N) (w f g h : ℕ → ℝ) (v : ℝ) :
    wt N w (fun k l m => v * f k * g l * h m) =
      v * lin N w f * lin N w g * lin N w h := by
  rw [show v * lin N w f * lin N w g * lin N w h = v * lin N w h * lin N w g * lin N w f by ring]
  simp only [wt, lin, mul_sum, sum_mul]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro m _
  ring

theorem lin_swap (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    lin N w (fun k => lin N w (fun l => f l k)) =
    lin N w (fun l => lin N w (f l)) := by
  simp only [lin,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  ring

theorem wt12 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f l k m) = wt N w f :=
  lin_swap N w (fun k l => lin N w (f k l))

theorem wt23 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f k m l) = wt N w f := by
  unfold wt
  simp only [lin_swap N w (f _)]

theorem wt312 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f m k l) = wt N w f := by
  rw [wt23 N w (fun k l m => f l k m), wt12]

theorem wt231 (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f l m k) = wt N w f := by
  rw [wt12 N w (fun k l m => f k m l), wt23]

theorem wt_add (N) (w : ℕ → ℝ) (f g : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f k l m + g k l m) = wt N w f + wt N w g := by
  simp only [wt,lin,mul_add,sum_add_distrib]

theorem wt_sub (N) (w : ℕ → ℝ) (f g : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => f k l m - g k l m) = wt N w f - wt N w g := by
  simp only [wt,lin,mul_sub,sum_sub_distrib]

theorem wt_two (N) (w : ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    wt N w (fun k l m => 2 * f k l m) = 2 * wt N w f := by
  simp only [two_mul,wt_add]

variable {N : ℕ} {x : ℕ → ℝ}

theorem synth (cut : ∀ i, N < i → x i = 0) {a : ℕ} (ha : 1 ≤ a) :
    lin N (diff x) (fun k => gate k a) = U x a := by
  have he : (Icc 1 N).filter (fun k => a ≤ k) = Icc a N := by
    ext k; simp only [mem_filter, mem_Icc]; omega
  unfold lin gate
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he]
  by_cases h : a ≤ N
  · have hh := sum_Icc_sub h (U x)
    unfold diff
    rw [sum_sub_distrib] at *
    have hv : U x (N+1) = 0 := by simp [U, cut _ (by omega : N < N+1)]
    linarith
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge h), U, cut a (by omega)]

theorem eval_ed (cut : ∀ i, N < i → x i = 0) :
    wt N (diff x) (ed N) = A N x * E3 N x := by
  unfold ed
  rw [wt_box N _ (fun k l m a b => Q a b * gate k a * gate l b * gate m b)]
  unfold A E3 box
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have ha' := (mem_Icc.mp ha).1
  have hb' := (mem_Icc.mp hb).1
  have hca := cr_pos ha'
  have hcb := cr_pos hb'
  rw [wt_prod N _ (fun k => gate k a) (fun l => gate l b) (fun m => gate m b),
    synth cut ha',synth cut hb']
  unfold U Q
  rw [← cr_cube b]
  field_simp

theorem eval_tri (cut : ∀ i, N < i → x i = 0) :
    wt N (diff x) (tri N) = C N x := by
  unfold tri
  rw [wt_box N _ (fun k l m a b => K a b * gate k a * gate l b * gate m (a+b))]
  unfold box C
  simp only
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have ha' := (mem_Icc.mp ha).1
  have hb' := (mem_Icc.mp hb).1
  have hc : 1 ≤ a+b := by omega
  have hca := cr_pos ha'
  have hcb := cr_pos hb'
  have hcc := cr_pos hc
  rw [wt_prod N _ (fun k => gate k a) (fun l => gate l b) (fun m => gate m (a+b)),
    synth cut ha',synth cut hb',synth cut hc]
  unfold U K
  rw [← Nat.cast_add, ← cr_cube (a+b)]
  field_simp

theorem eval_mix (cut : ∀ i, N < i → x i = 0) :
    wt N (diff x) (mix N) = 3 * (2 * A N x * E3 N x - C N x) := by
  unfold mix
  rw [wt_sub, wt_two, wt_add, wt_add, wt_add, wt_add,
    wt12 N _ (ed N), wt312 N _ (ed N), wt23 N _ (tri N), wt231 N _ (tri N),
    eval_ed cut, eval_tri cut]
  ring

theorem monotone_of_checks (hs : ShellOK) (hr : RowOK)
    (cut : ∀ i, N < i → x i = 0)
    (decr : ∀ n : ℕ, 1 ≤ n → n ≤ N →
       ((n+1:ℕ):ℝ) ^ (5/3:ℝ) * x (n+1) ≤ (n:ℝ) ^ (5/3:ℝ) * x n) :
    C N x ≤ 2 * A N x * E3 N x := by
  have hd (k) (hk : k ∈ Icc 1 N) : 0 ≤ diff x k := by
    unfold diff
    rw [U_eq,U_eq]
    exact sub_nonneg.mpr (decr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  have he : 0 ≤ wt N (diff x) (mix N) :=
    sum_nonneg fun k hk => mul_nonneg (hd k hk)
      (sum_nonneg fun l hl => mul_nonneg (hd l hl)
        (sum_nonneg fun m hm => mul_nonneg (hd m hm)
          (mix_nonneg hs hr (mem_Icc.mp hk).2 (mem_Icc.mp hl).2 (mem_Icc.mp hm).2)))
  rw [eval_mix cut] at he
  linarith

end Peng.Critical
