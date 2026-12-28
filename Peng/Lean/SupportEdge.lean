import PengCore

/-!
The directed pair estimate in the 103-support proof. All sums use the positive
support. Only the finite splitting certificate is a hypothesis of this file.
-/
noncomputable section
namespace Peng.Support
open Finset OMA.S_arxiv_2606_27606

/-- Site capacity, including the reserve on comparable indices. -/
def siteCap (w : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  if b = a then 89/100
  else if b < a ∧ a ≤ 4*b then 2 - (a:ℝ)/(5*b)
  else 2 + w a b / ratio a b

def edgeK (w h : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  Real.sqrt (h a b * (siteCap w a (a+b) - h a (a+b)))

def edgeTarget (r : ℝ) := (r^2+r+1) / Real.sqrt (r^3*(r+1))

/-- The pointwise input to the edge summation. The split h lies within
capacity at every site and has to cover only triples in the support. -/
structure EdgeCertificate (S : Finset ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  sparse : ∀ a ∈ S, ∀ b ∈ S, b ≤ 14*a → w a b = 0
  split : ∃ h : ℕ → ℕ → ℝ,
    (∀ a ∈ S, ∀ b ∈ S, 0 ≤ h a b ∧ h a b ≤ siteCap w a b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≤ b → a+b ∈ S →
      edgeTarget (ratio a b) ≤ edgeK w h a b +
        edgeK w h b a / (ratio a b * Real.sqrt (ratio a b))

namespace EdgeCalc

def scale (a : ℕ) := (a:ℝ)*Real.sqrt a

theorem scale_pos {a : ℕ} (ha : 1 ≤ a) : 0 < scale a := by
  unfold scale; positivity

theorem scale_sq (a : ℕ) : scale a ^ 2 = (a:ℝ)^3 := by
  unfold scale
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem scale_ratio (a b : ℕ) :
    ratio a b * Real.sqrt (ratio a b) = scale b / scale a := by
  unfold scale ratio
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  ring

theorem target_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    edgeTarget (ratio a b) * (scale b * scale (a+b)) = kernel a b := by
  have hh := ratio_pos ha hb
  have hb' := scale_pos hb
  have hc' : (0:ℝ) < ↑(a+b) := by positivity
  have hs : Real.sqrt (ratio a b ^ 3 * (ratio a b + 1)) =
      scale b * Real.sqrt ↑(a+b) / (a:ℝ)^2 := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [div_pow,mul_pow,scale_sq,Real.sq_sqrt hc'.le]
    unfold ratio
    rw [Nat.cast_add]
    field_simp
    ring
  unfold edgeTarget
  rw [hs, show scale (a+b) = (↑(a+b):ℝ)*Real.sqrt ↑(a+b) by rfl]
  unfold ratio kernel
  rw [Nat.cast_add]
  field_simp
  ring

theorem kernel_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {p q : ℝ}
    (h : edgeTarget (ratio a b) ≤ p + q / (ratio a b * Real.sqrt (ratio a b))) :
    kernel a b ≤ p * scale b * scale (a+b) + q * scale a * scale (a+b) := by
  have hp := scale_pos ha
  have hq := scale_pos hb
  have hr := scale_pos (a := a+b) (by omega)
  rw [← target_eq ha hb]
  rw [scale_ratio a b] at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ scale b * scale (a+b))).trans_eq ?_
  field_simp

def term (w h : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (a b : ℕ) :=
  edgeK w h a b * x a * v x b * v x (a+b)

theorem covered (w h : ℕ → ℕ → ℝ) {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : edgeTarget (ratio a b) ≤ edgeK w h a b +
      edgeK w h b a / (ratio a b * Real.sqrt (ratio a b))) :
    cubic x a b ≤ term w h x a b + term w h x b a := by
  have ht' := kernel_le ha hb ht
  have hh := mul_le_mul_of_nonneg_right ht' (mul_nonneg (mul_nonneg (hx a) (hx b)) (hx (a+b)))
  unfold term cubic v
  unfold scale at hh
  rw [Nat.add_comm b a]
  linarith only [hh]

theorem row (w h : ℕ → ℕ → ℝ) {S : Finset ℕ} {a : ℕ}
    (x : ℕ → ℝ) (hx : 0 ≤ x a)
    (hs : ∀ b ∈ S, 0 ≤ h a b ∧ h a b ≤ siteCap w a b)
    (hz : ∀ b ∈ S, a+b ∉ S → x (a+b) = 0) :
    2 * ∑ b ∈ S, term w h x a b ≤ ∑ b ∈ S, siteCap w a b * x a * v x b ^ 2 := by
  let src (b : ℕ) := h a b * x a * v x b ^ 2
  let dst (b : ℕ) := (siteCap w a b - h a b) * x a * v x b ^ 2
  let I := S.filter fun b => a+b ∈ S
  have sub : I.image (fun b => a+b) ⊆ S := by
    intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hj).2
  have hinj : Set.InjOn (fun b => a+b) ↑I :=
    fun _ _ _ _ he => Nat.add_left_cancel he
  have he : (∑ b ∈ I, term w h x a b) = ∑ b ∈ S, term w h x a b := by
    refine sum_filter_of_ne ?_
    intro b hb hn
    by_contra ht
    exact hn (by simp [term,v,hz b hb ht])
  rw [← he,mul_sum]
  calc
    _ ≤ ∑ b ∈ I, (src b + dst (a+b)) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      have hh := pair_square (hs b hb1).1 (sub_nonneg.mpr (hs (a+b) hb2).2)
        (v x b) (v x (a+b))
      dsimp only [src,dst,term,edgeK]
      linarith only [mul_le_mul_of_nonneg_left hh hx]
    _ ≤ (∑ b ∈ S, src b) + ∑ b ∈ S, dst b := by
      rw [sum_add_distrib,← sum_image hinj]
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun b hb _ => mul_nonneg (mul_nonneg (hs b hb).1 hx) (sq_nonneg _))
      · exact sum_le_sum_of_subset_of_nonneg sub
          (fun b hb _ => mul_nonneg (mul_nonneg (sub_nonneg.mpr (hs b hb).2) hx) (sq_nonneg _))
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [src,dst]; ring

theorem site (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw : b ≤ 14*a → w a b = 0) :
    siteCap w a b * x a * v x b ^ 2 =
      2 * x a * v x b ^ 2 -
      111/100 * (if b = a then y x b ^ 3 else 0) -
      1/5 * (if b < a ∧ a ≤ 4*b then y x b ^ 2 * y x a else 0) +
      w a b * y x a * y x b ^ 2 := by
  rw [v_sq]
  unfold siteCap y ratio
  by_cases h : b = a
  · subst b
    rw [hw (by omega)]
    simp only [if_true,lt_self_iff_false,false_and,if_false]
    ring
  rw [if_neg h,if_neg h]
  by_cases h' : b < a ∧ a ≤ 4*b
  · rw [if_pos h',if_pos h',hw (by omega)]
    field_simp
    ring
  · rw [if_neg h',if_neg h']
    field_simp
    ring

theorem site_sum (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (S : Finset ℕ)
    (hs : ∀ a ∈ S, 1 ≤ a) (hw : ∀ a ∈ S, ∀ b ∈ S, b ≤ 14*a → w a b = 0) :
    (∑ a ∈ S, ∑ b ∈ S, siteCap w a b * x a * v x b ^ 2) =
      2 * (∑ a ∈ S, x a) * (∑ b ∈ S, v x b ^ 2) -
      111/100 * (∑ b ∈ S, y x b ^ 3) -
      1/5 * (∑ b ∈ S, ∑ d ∈ S, if b < d ∧ d ≤ 4*b then y x b ^ 2 * y x d else 0) +
      ∑ a ∈ S, ∑ b ∈ S, w a b * y x a * y x b ^ 2 := by
  have he : (∑ a ∈ S, ∑ b ∈ S, siteCap w a b * x a * v x b ^ 2) =
      ∑ a ∈ S, ∑ b ∈ S,
        (2 * x a * v x b ^ 2 -
        111/100 * (if b = a then y x b ^ 3 else 0) -
        1/5 * (if b < a ∧ a ≤ 4*b then y x b ^ 2 * y x a else 0) +
        w a b * y x a * y x b ^ 2) := by
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    exact site w x (hs a ha) (hs b hb) (hw a ha b hb)
  have he1 : (∑ a ∈ S, ∑ b ∈ S, if b = a then y x b ^ 3 else 0) =
      ∑ a ∈ S, y x a ^ 3 := by
    refine sum_congr rfl fun a ha => ?_
    rw [sum_ite_eq',if_pos ha]
  have he2 : (∑ a ∈ S, ∑ b ∈ S, if b < a ∧ a ≤ 4*b then y x b ^ 2 * y x a else 0) =
      ∑ b ∈ S, ∑ a ∈ S, if b < a ∧ a ≤ 4*b then y x b ^ 2 * y x a else 0 := sum_comm
  rw [he]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,he1,he2,←sum_mul]

/-- Only supported triples need an edge comparison. -/
theorem sum_cubic {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) {S : Finset ℕ}
    (hs : ∀ a ∈ S, 1 ≤ a)
    (hz : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S → x (a+b) = 0)
    {w : ℕ → ℕ → ℝ} (cert : EdgeCertificate S w) :
    (∑ a ∈ S, ∑ b ∈ S, cubic x a b) ≤
      ∑ a ∈ S, ∑ b ∈ S, siteCap w a b * x a * v x b ^ 2 := by
  obtain ⟨h,hbounds,ht⟩ := cert.split
  let e := term w h x
  have cmp (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (hab : a ≤ b) :
      cubic x a b ≤ e a b + e b a := by
    by_cases hsum : a+b ∈ S
    · exact covered w h hx (hs a ha) (hs b hb) (ht a ha b hb hab hsum)
    · simp [cubic,e,term,v,Nat.add_comm b a,hz a ha b hb hsum]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (e a b + e b a) := by
      refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
      rcases le_total a b with hab|hab
      · exact cmp a ha b hb hab
      · rw [add_comm,show cubic x a b = cubic x b a by
          unfold cubic kernel; rw [Nat.add_comm b a]; ring]
        exact cmp b hb a ha hab
    _ = ∑ a ∈ S, 2 * ∑ b ∈ S, e a b := by
      have flip : (∑ a ∈ S, ∑ b ∈ S, e b a) = ∑ a ∈ S, ∑ b ∈ S, e a b := sum_comm
      simp only [sum_add_distrib,flip,two_mul]
    _ ≤ _ := sum_le_sum fun a ha => row w h x (hx a) (hbounds a ha) (hz a ha)

end EdgeCalc

/-- Summing the pointwise certificate on the actual support pays for the cubic
term while leaving both a diagonal and a directed-pair reserve. -/
theorem edge_bound (N : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, N < i → x i = 0) (w : ℕ → ℕ → ℝ)
    (cert : EdgeCertificate ((Icc 1 N).filter (fun a => 0 < x a)) w) :
    let S := (Icc 1 N).filter (fun a => 0 < x a)
    let z := y x
    C N x ≤ 2*A N x*E3 N x - 111/100*(∑ b ∈ S, z b^3) -
      1/5*(∑ b ∈ S, ∑ d ∈ S, if b < d ∧ d ≤ 4*b then z b^2 * z d else 0) +
      ∑ a ∈ S, ∑ b ∈ S, w a b * z a * z b^2 := by
  let S := (Icc 1 N).filter (fun a => 0 < x a)
  have hs : ∀ a ∈ S, 1 ≤ a := fun _ ha => (mem_Icc.mp (mem_filter.mp ha).1).1
  have hz (a : ℕ) (ha : 1 ≤ a) (hn : a ∉ S) : x a = 0 := by
    by_cases he : a ≤ N
    · exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, he⟩, h⟩)) (hx a)
    · exact cut a (lt_of_not_ge he)
  have hz' : ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S → x (a+b) = 0 :=
    fun a ha b _ => hz (a+b) (by have := hs a ha; omega)
  have drop (f : ℕ → ℝ) (h : ∀ a, x a = 0 → f a = 0) :
      (∑ a ∈ S, f a) = ∑ a ∈ Icc 1 N, f a :=
    sum_subset (filter_subset _ _) fun a ha hn => h a (hz a (mem_Icc.mp ha).1 hn)
  have heA : (∑ a ∈ S, x a) = A N x := drop x fun _ h => h
  have heE : (∑ b ∈ S, v x b ^ 2) = E3 N x := by
    rw [← energy]
    exact drop _ fun b h => by simp [v,h]
  have heC : (∑ a ∈ S, ∑ b ∈ S, cubic x a b) = C N x := by
    rw [drop (fun a => ∑ b ∈ S, cubic x a b) (by intro a h; simp [cubic,h])]
    refine sum_congr rfl fun a _ => ?_
    exact drop (cubic x a) fun b h => by simp [cubic,h]
  have hh := EdgeCalc.sum_cubic hx hs hz' cert
  rw [EdgeCalc.site_sum w x S hs cert.sparse,heA,heE,heC] at hh
  exact hh

end Peng.Support
