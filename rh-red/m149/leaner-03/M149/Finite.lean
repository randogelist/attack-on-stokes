import M149.Search
namespace M149.Bounded
set_option autoImplicit false
set_option maxHeartbeats 200000

abbrev Interval := ℕ × ℕ
def plus (x y : Interval) : Interval := (x.1+y.1,x.2+y.2)
def encloses (p : Interval) (v : ℕ) := 2^p.1 ≤ v^64 ∧ v^64 ≤ 2^p.2

theorem en_mul {x y : Interval} {a b : ℕ} (u : encloses x a) (v : encloses y b) :
    encloses (plus x y) (a*b) := by
  unfold encloses plus
  simp only [Nat.pow_add,Nat.mul_pow]
  exact ⟨Nat.mul_le_mul u.1 v.1,Nat.mul_le_mul u.2 v.2⟩

def contribution (p : ℕ) : Interval :=
  if Nat.Prime p then
    let l := (p^64).log2
    (l,l+1)
  else (0,0)

def factor (q i : ℕ) := if Nat.Prime (q*i+1) then q*i+1 else 1
def slope (q t : ℕ) := ∏ i ∈ Finset.Icc 1 t, factor q i

theorem dyadic (x : ℕ) (nz : x ≠ 0) : 2^x.log2 ≤ x ∧ x ≤ 2^(x.log2+1) :=
  ⟨Nat.log2_self_le nz, Nat.le_of_lt Nat.lt_log2_self⟩

theorem factor_ok (q i : ℕ) : encloses (contribution (q*i+1)) (factor q i) := by
  unfold contribution factor
  split
  · have nz : (q*i+1)^64 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (Nat.succ_pos _))
    simp only [encloses]
    exact dyadic _ nz
  · simp [encloses]

theorem icc (t : ℕ) : Finset.Icc 1 (t+1) = insert (t+1) (Finset.Icc 1 t) := by
  ext i
  simp only [Finset.mem_insert,Finset.mem_Icc]
  omega

theorem slope_step (q t : ℕ) : slope q (t+1) = slope q t * factor q (t+1) := by
  rw [slope, icc, Finset.prod_insert (by simp), Nat.mul_comm]
  rfl

theorem product_step (q t : ℕ) : U q (t+1) = U q t * slope q t := by
  rw [U_eq,U_eq,remProd,remProd,slope,← Finset.prod_mul_distrib]
  change (∏ i ∈ Finset.Icc 1 (t+1), weight q (t+1) i) = _
  rw [icc,Finset.prod_insert (by simp),show weight q (t+1) (t+1)=1 by simp [weight],Nat.one_mul]
  refine Finset.prod_congr rfl ?_
  intro i hi
  have he : t+1-i=t-i+1 := by have := (Finset.mem_Icc.mp hi).2; omega
  unfold weight factor
  rw [he]
  split <;> simp [Nat.pow_succ]

structure Acc where
  w : Interval
  u : Interval
  table : Array Interval

def advance (q : ℕ) (s : Acc) (j : ℕ) : Acc :=
  let v := plus s.u s.w
  ⟨plus s.w (contribution (q*(j+1)+1)),v,s.table.push v⟩
def build (q t : ℕ) := (List.range t).foldl (advance q) ⟨(0,0),(0,0),#[(0,0)]⟩

theorem build_step (q t : ℕ) : build q (t+1) = advance q (build q t) t := by
  simp [build,List.range_succ]

theorem valid (q t : ℕ) :
    encloses (build q t).w (slope q t) ∧ encloses (build q t).u (U q t) ∧
    (build q t).table.size = t+1 := by
  induction t with
  | zero =>
    simp [encloses,build,slope,U]
  | succ t ih =>
    rw [build_step,slope_step,product_step]
    exact ⟨en_mul ih.1 (factor_ok q (t+1)),en_mul ih.2.1 ih.1,by simp [advance,ih.2.2]⟩

def lookup (a : Array Interval) (i : ℕ) := a[i]?.getD (0,0)

theorem table_ok (q t i : ℕ) (hi : i ≤ t) :
    encloses (lookup (build q t).table i) (U q i) := by
  induction t with
  | zero =>
    rw [show i=0 by omega]
    exact (valid q 0).2.1
  | succ t ih =>
    have hsize := (valid q t).2.2
    rw [build_step,lookup]
    simp only [advance,Array.getElem?_push,hsize]
    by_cases h : i=t+1
    · subst i
      rw [if_pos rfl]
      have a := (valid q (t+1)).2.1
      rw [build_step] at a
      exact a
    · rw [if_neg h]
      exact ih (by omega)

theorem compare_sound {a b : ℕ} {u v : Interval} (ha : encloses u a) (hb : encloses v b)
    (test : u.2 ≤ v.1*4) : a ≤ b^4 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 64 ≠ 0)).mp
  calc
    _ ≤ 2^u.2 := ha.2
    _ ≤ 2^(v.1*4) := Nat.pow_le_pow_right (by decide) test
    _ = (2^v.1)^4 := Nat.pow_mul _ _ _
    _ ≤ (b^64)^4 := Nat.pow_le_pow_left hb.1 4
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 64 4]

def checkRow (q : ℕ) :=
  let a := (build q 130050).table
  (List.range 256).all fun n =>
    decide (n ≤ q) || decide ((lookup a (2*n^2)).2 ≤ (lookup a (n*(n+q))).1*4)

def checkAll := (List.range 98).all fun i => checkRow (i+2)

theorem checked (cert : checkAll = true) (q n : ℕ) (hq : 2 ≤ q) (hn : q < n)
    (h100 : q < 100) (h256 : n < 256) : A q n ≤ B q n := by
  have h := List.all_eq_true.mp cert (q-2) (List.mem_range.mpr (by omega))
  rw [show q-2+2=q by omega] at h
  have ht := List.all_eq_true.mp h n (List.mem_range.mpr h256)
  simp only [decide_eq_false (by omega : ¬n ≤ q),Bool.false_or,decide_eq_true_iff] at ht
  have h1 : 2*n^2 ≤ 130050 :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega : n ≤ 255) 2))
  have h2 : n*(n+q) ≤ 130050 := by
    exact (Nat.mul_le_mul (by omega : n ≤ 255) (by omega : n+q ≤ 510))
  exact compare_sound (table_ok q _ _ h1) (table_ok q _ _ h2) ht

end M149.Bounded
