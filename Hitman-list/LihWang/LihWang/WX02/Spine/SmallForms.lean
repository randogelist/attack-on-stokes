import LihWang.WX02.Spine.SmallReplay

/-!
Prepare the full collection of 12 targets and 379 generator columns for
reduction. Each extra signed column is itself a zero marginal, which
keeps dependencies between the terminal words explicit.
-/

noncomputable section
namespace LihWang.WX02.SmallReplay
open SixReplay Finset

set_option maxHeartbeats 2000000

def controlWords : ℕ → Form
  | 0 => [(23976,[0,11]),(16000,[0,11,22]),(4000,[0,11,22,33])]
  | 1 => [(23976,[0,11]),(20000,[0,11,22]),(5000,[0,11,22,33])]
  | 2 => [(23976,[0,11]),(24000,[0,11,22]),(7000,[0,11,22,33])]
  | 3 => [(4799760,[0,11]),(4800000,[0,11,22]),(2400000,[0,11,22,33]),(480000,[0,11,22,33,44])]
  | 4 => [(4799760,[0,11]),(5600000,[0,11,22]),(2800000,[0,11,22,33]),(560000,[0,11,22,33,44])]
  | 5 => [(4799760,[0,11]),(6400000,[0,11,22]),(3400000,[0,11,22,33]),(680000,[0,11,22,33,44])]
  | 6 => [(4799760,[0,11]),(7200000,[0,11,22]),(4200000,[0,11,22,33]),(900000,[0,11,22,33,44])]
  | 7 => [(3455994240,[0,11]),(4608000000,[0,11,22]),(3456000000,[0,11,22,33]),(1382400000,[0,11,22,33,44]),(230400000,[0,11,22,33,44,55])]
  | 8 => [(3455994240,[0,11]),(5184000000,[0,11,22]),(3888000000,[0,11,22,33]),(1555200000,[0,11,22,33,44]),(259200000,[0,11,22,33,44,55])]
  | 9 => [(3455994240,[0,11]),(5760000000,[0,11,22]),(4464000000,[0,11,22,33]),(1785600000,[0,11,22,33,44]),(297600000,[0,11,22,33,44,55])]
  | 10 => [(3455994240,[0,11]),(6336000000,[0,11,22]),(5184000000,[0,11,22,33]),(2116800000,[0,11,22,33,44]),(352800000,[0,11,22,33,44,55])]
  | 11 => [(3455994240,[0,11]),(6912000000,[0,11,22]),(6048000000,[0,11,22,33]),(2592000000,[0,11,22,33,44]),(446400000,[0,11,22,33,44,55])]
  | _ => []

theorem four_form (L : WordValues) (z : ℕ) (hz : z < 3) :
    fourControl (diag 4 L) z = assess L (controlWords (z)) := by
  have h2 : diag 4 L 2 = 6 * L [0,11] := by
    change ((6 : ℕ) : ℝ) * L [0,11] = _
    rw [Nat.cast_ofNat]
  have h3 : diag 4 L 3 = 4 * L [0,11,22] := by
    change ((4 : ℕ) : ℝ) * L [0,11,22] = _
    rw [Nat.cast_ofNat]
  have h4 : diag 4 L 4 = L [0,11,22,33] := by
    change ((1 : ℕ) : ℝ) * L [0,11,22,33] = _
    rw [Nat.cast_one, one_mul]
  unfold fourControl
  rw [h2, h3, h4]
  interval_cases z <;> norm_num [controlWords, assess] <;> ring

theorem five_form (L : WordValues) (z : ℕ) (hz : z < 4) :
    fiveControl (diag 5 L) z = assess L (controlWords (3+z)) := by
  have h2 : diag 5 L 2 = 10 * L [0,11] := by
    change ((10 : ℕ) : ℝ) * L [0,11] = _
    rw [Nat.cast_ofNat]
  have h3 : diag 5 L 3 = 10 * L [0,11,22] := by
    change ((10 : ℕ) : ℝ) * L [0,11,22] = _
    rw [Nat.cast_ofNat]
  have h4 : diag 5 L 4 = 5 * L [0,11,22,33] := by
    change ((5 : ℕ) : ℝ) * L [0,11,22,33] = _
    rw [Nat.cast_ofNat]
  have h5 : diag 5 L 5 = L [0,11,22,33,44] := by
    change ((1 : ℕ) : ℝ) * L [0,11,22,33,44] = _
    rw [Nat.cast_one, one_mul]
  unfold fiveControl
  rw [h2, h3, h4, h5]
  interval_cases z <;> norm_num [controlWords, assess] <;> ring

theorem six_form (L : WordValues) (z : ℕ) (hz : z < 5) :
    orderSixControl (diag 6 L) z = assess L (controlWords (7+z)) := by
  have h2 : diag 6 L 2 = 15 * L [0,11] := by
    change ((15 : ℕ) : ℝ) * L [0,11] = _
    rw [Nat.cast_ofNat]
  have h3 : diag 6 L 3 = 20 * L [0,11,22] := by
    change ((20 : ℕ) : ℝ) * L [0,11,22] = _
    rw [Nat.cast_ofNat]
  have h4 : diag 6 L 4 = 15 * L [0,11,22,33] := by
    change ((15 : ℕ) : ℝ) * L [0,11,22,33] = _
    rw [Nat.cast_ofNat]
  have h5 : diag 6 L 5 = 6 * L [0,11,22,33,44] := by
    change ((6 : ℕ) : ℝ) * L [0,11,22,33,44] = _
    rw [Nat.cast_ofNat]
  have h6 : diag 6 L 6 = L [0,11,22,33,44,55] := by
    change ((1 : ℕ) : ℝ) * L [0,11,22,33,44,55] = _
    rw [Nat.cast_one, one_mul]
  unfold orderSixControl scaledQuartic
  rw [h2, h3, h4, h5, h6]
  interval_cases z <;> norm_num [controlWords, assess] <;> ring

private def correction : ℕ → ℤ × List ℕ
  | 20 => (1,[0,10,20,30])
  | 21 => (-1,[1,11,20,30])
  | 22 => (1,[0,10,20,30,0])
  | 23 => (-1,[1,11,20,30,0])
  | 24 => (-1,[0,11,21,30,0])
  | 25 => (-1,[1,11,21,30,0])
  | 26 => (-1,[0,11,21,31,0])
  | 27 => (1,[2,12,21,31,0])
  | 28 => (1,[1,12,22,30,1])
  | 34 => (-1,[0,10,20,30,0])
  | 35 => (1,[0,11,21,30,0])
  | 36 => (1,[0,11,21,31,0])
  | 37 => (-1,[2,12,21,31,0])
  | 78 => (1,[0,10,20,30,40])
  | 79 => (1,[1,11,20,30,40])
  | 80 => (1,[1,11,21,30,40])
  | 81 => (1,[2,12,21,31,40])
  | 96 => (-1,[0,10,20,30,40])
  | 97 => (-1,[2,12,21,31,40])
  | 109 => (-1,[1,11,20,30,40])
  | 135 => (-9,[1,11,21,31,41,50])
  | 140 => (9,[2,12,22,31,41,50])
  | 161 => (-9,[1,11,21,31,40,50])
  | 188 => (9,[0,10,20,30,40,50])
  | 200 => (-9,[0,10,20,30,40,50])
  | _ => (0,[])

/-- Combine identical monomials before squaring. In the six-row case
all terms without a placeholder otherwise occur nine times. -/
private def addTerm (a : ℤ × List ℕ) : Form → Form
  | [] => [a]
  | b::t =>
    if a.2 = b.2 then (a.1+b.1,b.2)::t else b :: addTerm a t

def compress : Form → Form
  | [] => []
  | a::f => if a.1 = 0 then compress f else addTerm a (compress f)

private theorem addTerm_value (L : WordValues) (a : ℤ × List ℕ) (g : Form) :
    assess L (addTerm a g) = (a.1 : ℝ)*L a.2 + assess L g := by
  induction g with
  | nil => simp [addTerm, assess]
  | cons b g ih =>
    rw [addTerm]
    split_ifs with h
    · simp only [assess_cons, h, Int.cast_add]
      ring
    · rw [assess_cons, ih, assess_cons L b g]
      ring

theorem compress_value (L : WordValues) (f : Form) :
    assess L (compress f) = assess L f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    rw [compress, assess_cons]
    split_ifs with h
    · rw [h, Int.cast_zero, zero_mul, zero_add, ih]
    · rw [addTerm_value, ih]

private theorem prefix_value (L : WordValues) (a : ℤ × List ℕ) (g : Form) :
    assess L (translate a g) =
      (a.1 : ℝ) * assess (fun t => L (a.2 ++ t)) g := by
  induction g with
  | nil => simp [translate, assess]
  | cons b g ih =>
    rw [show translate a (b::g) = (a.1*b.1,a.2 ++ b.2) :: translate a g by rfl,
      assess_cons, ih, assess_cons]
    change (((a.1*b.1 : ℤ) : ℝ)*L (a.2 ++ b.2) + _) = _
    rw [Int.cast_mul]
    ring

private theorem product_value (L : WordValues) (f g : Form) :
    assess L (times f g) = assess (fun s => assess (fun t => L (s++t)) g) f := by
  have happ (r s : Form) : assess L (r++s) = assess L r + assess L s := by
    simp [assess]
  induction f with
  | nil => simp [times, assess]
  | cons a f ih =>
    rw [times, happ, prefix_value, ih, assess_cons]

def shortExpansion (g : Generator) : Form :=
  times (factors g.1) (times (compress g.2) (compress g.2))

theorem short_value (L : WordValues) (g : Generator) :
    assess L (shortExpansion g) = assess L (expanded g) := by
  have hs (M : WordValues) :
      assess M (times (compress g.2) (compress g.2)) = assess M (times g.2 g.2) := by
    rw [product_value, product_value, compress_value]
    have he : (fun s => assess (fun t => M (s++t)) (compress g.2)) =
        (fun s => assess (fun t => M (s++t)) g.2) := by
      funext s
      exact compress_value _ _
    rw [he]
  rw [shortExpansion, expanded, product_value, product_value L (factors g.1) (times g.2 g.2)]
  exact congrArg (fun F : WordValues => assess F (factors g.1))
    (funext fun s => hs (fun t => L (s++t)))

private def marginalForm : ℕ → ℤ → List ℕ → Form
  | 0, _, _ => []
  | k+1, s, t => (s,(10*k)::t) :: marginalForm k s t

private theorem marginal_value (k : ℕ) (s : ℤ) (t : List ℕ) (L : WordValues) :
    assess L (marginalForm k s t) =
      (s : ℝ) * ∑ i ∈ range k, L ((10*i)::t) := by
  induction k with
  | zero => simp [marginalForm, assess]
  | succ k ih =>
    rw [marginalForm, assess_cons, ih, sum_range_succ]
    ring

def generatorWords (n j : ℕ) : Form :=
  shortExpansion (item j) ++
    if (correction j).1 = 0 then []
    else marginalForm n (correction j).1 (correction j).2

theorem generator_value {n : ℕ} [NeZero n] {L : WordValues} (h : Laws n L) (j : ℕ) :
    assess L (generatorWords n j) = assess L (expanded (item j)) := by
  have happ (f g : Form) : assess L (f++g) = assess L f + assess L g := by
    simp [assess]
  unfold generatorWords
  rw [happ, short_value]
  split_ifs
  · simp [assess]
  · have hs : (∑ i ∈ range n, L ((10*i)::(correction j).2)) = 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => L ((10*i)::(correction j).2)) n]
      simpa using h.marginal 0 (correction j).2
    rw [marginal_value, hs, mul_zero, add_zero]

def scaledEntry (n j i : ℕ) : ℤ :=
  ((if n = 6 then 9 else 1 : ℤ) * ((max 1 (coordinateScale j) : ℕ) : ℤ)) * entry j i

theorem dot_scaled (n j : ℕ) (B : Fin 60 → ℝ) :
    dot B (scaledEntry n j) = multiplier n j * dot B (entry j) := by
  unfold dot multiplier
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i _
  simp only [scaledEntry, Int.cast_mul, Int.cast_natCast, mul_assoc]
  split_ifs <;> norm_num

end LihWang.WX02.SmallReplay
end
