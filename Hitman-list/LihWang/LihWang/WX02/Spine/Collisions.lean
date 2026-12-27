import LihWang.WX02.Spine.Blocks

/-! No matrix-specific identities are assumed. Each merge is reindexed
by an explicit row permutation and a permutation of the remaining blocks.
The 23 partitions of orders four through six yield the grouped formulas. -/

namespace LihWang.WX02.SixReplay.Blocks
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
set_option maxHeartbeats 600000

def p4 : Fin 4 → Fin 1 := ![0,0,0,0]
def p22 : Fin 4 → Fin 2 := ![0,0,1,1]
def p13 : Fin 4 → Fin 2 := ![0,1,1,1]
def p112 : Fin 4 → Fin 3 := ![0,1,2,2]
def p1111 : Fin 4 → Fin 4 := ![0,1,2,3]

def p5 : Fin 5 → Fin 1 := ![0,0,0,0,0]
def p23 : Fin 5 → Fin 2 := ![0,0,1,1,1]
def p14 : Fin 5 → Fin 2 := ![0,1,1,1,1]
def p122 : Fin 5 → Fin 3 := ![0,1,1,2,2]
def p113 : Fin 5 → Fin 3 := ![0,1,2,2,2]
def p1112 : Fin 5 → Fin 4 := ![0,1,2,3,3]
def p11111 : Fin 5 → Fin 5 := ![0,1,2,3,4]

def p6 : Fin 6 → Fin 1 := ![0,0,0,0,0,0]
def p33 : Fin 6 → Fin 2 := ![0,0,0,1,1,1]
def p24 : Fin 6 → Fin 2 := ![0,0,1,1,1,1]
def p222 : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
def p15 : Fin 6 → Fin 2 := ![0,1,1,1,1,1]
def p123 : Fin 6 → Fin 3 := ![0,1,1,2,2,2]
def p114 : Fin 6 → Fin 3 := ![0,1,2,2,2,2]
def p1122 : Fin 6 → Fin 4 := ![0,1,2,2,3,3]
def p1113 : Fin 6 → Fin 4 := ![0,1,2,3,3,3]
def p11112 : Fin 6 → Fin 5 := ![0,1,2,3,4,4]
def p111111 : Fin 6 → Fin 6 := ![0,1,2,3,4,5]

private theorem reduce_22 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p22 + distinctSum A R p4 = freeSum A R p22 := by
  have e0 : distinctSum A R (merge p22 0) = distinctSum A R p4 := by
    exact relabel A R (by decide) ![0,1,2,3] ![0,1,2,3]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p22
  rw [two_blocks A R p22] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p22 + distinctSum A R (merge p22 0) = _ at h
  linarith only [h, e0]

private theorem reduce_13 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p13 + distinctSum A R p4 = 0 := by
  have e0 : distinctSum A R (merge p13 0) = distinctSum A R p4 := by
    exact relabel A R (by decide) ![0,1,2,3] ![0,1,2,3]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p13
  rw [single hA R p13 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p13 + distinctSum A R (merge p13 0) = _ at h
  linarith only [h, e0]

private theorem reduce_112 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p112 + (distinctSum A R p22 +
      distinctSum A R p13) = 0 := by
  have e0 : distinctSum A R (merge p112 0) = distinctSum A R p22 := by
    exact relabel A R (by decide) ![0,1,2,3] ![0,1,2,3]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p112 1) = distinctSum A R p13 := by
    exact relabel A R (by decide) ![1,0,2,3] ![1,0,2,3]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have h := step A R p112
  rw [single hA R p112 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p112 + (distinctSum A R (merge p112 0) + distinctSum A R (merge p112 1)) = _ at h
  linarith only [h, e0, e1]

private theorem reduce_1111 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p1111 + (distinctSum A R p112 +
      distinctSum A R p112 +
      distinctSum A R p112) = 0 := by
  have e0 : distinctSum A R (merge p1111 0) = distinctSum A R p112 := by
    exact relabel A R (by decide) ![2,3,0,1] ![2,3,0,1]
      ![1,2,0] ![2,0,1] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p1111 1) = distinctSum A R p112 := by
    exact relabel A R (by decide) ![2,0,3,1] ![1,3,0,2]
      ![0,2,1] ![0,2,1] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p1111 2) = distinctSum A R p112 := by
    exact relabel A R (by decide) ![2,0,1,3] ![1,2,0,3]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have h := step A R p1111
  rw [single hA R p1111 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p1111 + (distinctSum A R (merge p1111 0) + (distinctSum A R (merge p1111 1) + distinctSum A R (merge p1111 2))) = _ at h
  linarith only [h, e0, e1, e2]

private theorem reduce_23 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p23 + distinctSum A R p5 = freeSum A R p23 := by
  have e0 : distinctSum A R (merge p23 0) = distinctSum A R p5 := by
    exact relabel A R (by decide) ![0,1,2,3,4] ![0,1,2,3,4]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p23
  rw [two_blocks A R p23] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p23 + distinctSum A R (merge p23 0) = _ at h
  linarith only [h, e0]

private theorem reduce_14 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p14 + distinctSum A R p5 = 0 := by
  have e0 : distinctSum A R (merge p14 0) = distinctSum A R p5 := by
    exact relabel A R (by decide) ![0,1,2,3,4] ![0,1,2,3,4]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p14
  rw [single hA R p14 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p14 + distinctSum A R (merge p14 0) = _ at h
  linarith only [h, e0]

private theorem reduce_122 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p122 + (distinctSum A R p23 +
      distinctSum A R p23) = 0 := by
  have e0 : distinctSum A R (merge p122 0) = distinctSum A R p23 := by
    exact relabel A R (by decide) ![2,3,4,0,1] ![3,4,0,1,2]
      ![1,0] ![1,0] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p122 1) = distinctSum A R p23 := by
    exact relabel A R (by decide) ![2,0,1,3,4] ![1,2,0,3,4]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have h := step A R p122
  rw [single hA R p122 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p122 + (distinctSum A R (merge p122 0) + distinctSum A R (merge p122 1)) = _ at h
  linarith only [h, e0, e1]

private theorem reduce_113 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p113 + (distinctSum A R p23 +
      distinctSum A R p14) = 0 := by
  have e0 : distinctSum A R (merge p113 0) = distinctSum A R p23 := by
    exact relabel A R (by decide) ![0,1,2,3,4] ![0,1,2,3,4]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p113 1) = distinctSum A R p14 := by
    exact relabel A R (by decide) ![1,0,2,3,4] ![1,0,2,3,4]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have h := step A R p113
  rw [single hA R p113 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p113 + (distinctSum A R (merge p113 0) + distinctSum A R (merge p113 1)) = _ at h
  linarith only [h, e0, e1]

private theorem reduce_1112 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p1112 + (distinctSum A R p122 +
      distinctSum A R p122 +
      distinctSum A R p113) = 0 := by
  have e0 : distinctSum A R (merge p1112 0) = distinctSum A R p122 := by
    exact relabel A R (by decide) ![1,2,0,3,4] ![2,0,1,3,4]
      ![1,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p1112 1) = distinctSum A R p122 := by
    exact relabel A R (by decide) ![1,0,2,3,4] ![1,0,2,3,4]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p1112 2) = distinctSum A R p113 := by
    exact relabel A R (by decide) ![2,0,1,3,4] ![1,2,0,3,4]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have h := step A R p1112
  rw [single hA R p1112 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p1112 + (distinctSum A R (merge p1112 0) + (distinctSum A R (merge p1112 1) + distinctSum A R (merge p1112 2))) = _ at h
  linarith only [h, e0, e1, e2]

private theorem reduce_11111 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p11111 + (distinctSum A R p1112 +
      distinctSum A R p1112 +
      distinctSum A R p1112 +
      distinctSum A R p1112) = 0 := by
  have e0 : distinctSum A R (merge p11111 0) = distinctSum A R p1112 := by
    exact relabel A R (by decide) ![3,4,0,1,2] ![2,3,4,0,1]
      ![1,2,3,0] ![3,0,1,2] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p11111 1) = distinctSum A R p1112 := by
    exact relabel A R (by decide) ![3,0,4,1,2] ![1,3,4,0,2]
      ![0,2,3,1] ![0,3,1,2] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p11111 2) = distinctSum A R p1112 := by
    exact relabel A R (by decide) ![3,0,1,4,2] ![1,2,4,0,3]
      ![0,1,3,2] ![0,1,3,2] (by decide) (by decide) (by decide)
  have e3 : distinctSum A R (merge p11111 3) = distinctSum A R p1112 := by
    exact relabel A R (by decide) ![3,0,1,2,4] ![1,2,3,0,4]
      ![0,1,2,3] ![0,1,2,3] (by decide) (by decide) (by decide)
  have h := step A R p11111
  rw [single hA R p11111 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p11111 + (distinctSum A R (merge p11111 0) + (distinctSum A R (merge p11111 1) + (distinctSum A R (merge p11111 2) + distinctSum A R (merge p11111 3)))) = _ at h
  linarith only [h, e0, e1, e2, e3]

private theorem reduce_33 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p33 + distinctSum A R p6 = freeSum A R p33 := by
  have e0 : distinctSum A R (merge p33 0) = distinctSum A R p6 := by
    exact relabel A R (by decide) ![0,1,2,3,4,5] ![0,1,2,3,4,5]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p33
  rw [two_blocks A R p33] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p33 + distinctSum A R (merge p33 0) = _ at h
  linarith only [h, e0]

private theorem reduce_24 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p24 + distinctSum A R p6 = freeSum A R p24 := by
  have e0 : distinctSum A R (merge p24 0) = distinctSum A R p6 := by
    exact relabel A R (by decide) ![0,1,2,3,4,5] ![0,1,2,3,4,5]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p24
  rw [two_blocks A R p24] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p24 + distinctSum A R (merge p24 0) = _ at h
  linarith only [h, e0]

private theorem reduce_222 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p222 + (distinctSum A R p24 +
      distinctSum A R p24) = freeSum A R p222 - freeSum A R p24 := by
  have e0 : distinctSum A R (merge p222 0) = distinctSum A R p24 := by
    exact relabel A R (by decide) ![2,3,4,5,0,1] ![4,5,0,1,2,3]
      ![1,0] ![1,0] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p222 1) = distinctSum A R p24 := by
    exact relabel A R (by decide) ![2,3,0,1,4,5] ![2,3,0,1,4,5]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have h := step A R p222
  have hc : mixed A R p222 + freeSum A R p24 = freeSum A R p222 := by
    have hb := three_blocks A R p222
    rw [show (fun i => (![0,1,1] : Fin 3 → Fin 2) (p222 i)) = p24 by
      funext i; fin_cases i <;> rfl] at hb
    exact hb
  rw [eq_sub_of_add_eq hc] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p222 + (distinctSum A R (merge p222 0) + distinctSum A R (merge p222 1)) = _ at h
  linarith only [h, e0, e1]

private theorem reduce_15 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p15 + distinctSum A R p6 = 0 := by
  have e0 : distinctSum A R (merge p15 0) = distinctSum A R p6 := by
    exact relabel A R (by decide) ![0,1,2,3,4,5] ![0,1,2,3,4,5]
      ![0] ![0] (by decide) (by decide) (by decide)
  have h := step A R p15
  rw [single hA R p15 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p15 + distinctSum A R (merge p15 0) = _ at h
  linarith only [h, e0]

private theorem reduce_123 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p123 + (distinctSum A R p33 +
      distinctSum A R p24) = 0 := by
  have e0 : distinctSum A R (merge p123 0) = distinctSum A R p33 := by
    exact relabel A R (by decide) ![0,1,2,3,4,5] ![0,1,2,3,4,5]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p123 1) = distinctSum A R p24 := by
    exact relabel A R (by decide) ![2,0,1,3,4,5] ![1,2,0,3,4,5]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have h := step A R p123
  rw [single hA R p123 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p123 + (distinctSum A R (merge p123 0) + distinctSum A R (merge p123 1)) = _ at h
  linarith only [h, e0, e1]

private theorem reduce_114 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p114 + (distinctSum A R p24 +
      distinctSum A R p15) = 0 := by
  have e0 : distinctSum A R (merge p114 0) = distinctSum A R p24 := by
    exact relabel A R (by decide) ![0,1,2,3,4,5] ![0,1,2,3,4,5]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p114 1) = distinctSum A R p15 := by
    exact relabel A R (by decide) ![1,0,2,3,4,5] ![1,0,2,3,4,5]
      ![0,1] ![0,1] (by decide) (by decide) (by decide)
  have h := step A R p114
  rw [single hA R p114 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p114 + (distinctSum A R (merge p114 0) + distinctSum A R (merge p114 1)) = _ at h
  linarith only [h, e0, e1]

private theorem reduce_1122 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p1122 + (distinctSum A R p222 +
      distinctSum A R p123 +
      distinctSum A R p123) = 0 := by
  have e0 : distinctSum A R (merge p1122 0) = distinctSum A R p222 := by
    exact relabel A R (by decide) ![0,1,2,3,4,5] ![0,1,2,3,4,5]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p1122 1) = distinctSum A R p123 := by
    exact relabel A R (by decide) ![3,0,4,5,1,2] ![1,4,5,0,2,3]
      ![0,2,1] ![0,2,1] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p1122 2) = distinctSum A R p123 := by
    exact relabel A R (by decide) ![3,0,1,2,4,5] ![1,2,3,0,4,5]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have h := step A R p1122
  rw [single hA R p1122 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p1122 + (distinctSum A R (merge p1122 0) + (distinctSum A R (merge p1122 1) + distinctSum A R (merge p1122 2))) = _ at h
  linarith only [h, e0, e1, e2]

private theorem reduce_1113 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p1113 + (distinctSum A R p123 +
      distinctSum A R p123 +
      distinctSum A R p114) = 0 := by
  have e0 : distinctSum A R (merge p1113 0) = distinctSum A R p123 := by
    exact relabel A R (by decide) ![1,2,0,3,4,5] ![2,0,1,3,4,5]
      ![1,0,2] ![1,0,2] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p1113 1) = distinctSum A R p123 := by
    exact relabel A R (by decide) ![1,0,2,3,4,5] ![1,0,2,3,4,5]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p1113 2) = distinctSum A R p114 := by
    exact relabel A R (by decide) ![2,0,1,3,4,5] ![1,2,0,3,4,5]
      ![0,1,2] ![0,1,2] (by decide) (by decide) (by decide)
  have h := step A R p1113
  rw [single hA R p1113 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p1113 + (distinctSum A R (merge p1113 0) + (distinctSum A R (merge p1113 1) + distinctSum A R (merge p1113 2))) = _ at h
  linarith only [h, e0, e1, e2]

private theorem reduce_11112 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p11112 + (distinctSum A R p1122 +
      distinctSum A R p1122 +
      distinctSum A R p1122 +
      distinctSum A R p1113) = 0 := by
  have e0 : distinctSum A R (merge p11112 0) = distinctSum A R p1122 := by
    exact relabel A R (by decide) ![2,3,0,1,4,5] ![2,3,0,1,4,5]
      ![1,2,0,3] ![2,0,1,3] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p11112 1) = distinctSum A R p1122 := by
    exact relabel A R (by decide) ![2,0,3,1,4,5] ![1,3,0,2,4,5]
      ![0,2,1,3] ![0,2,1,3] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p11112 2) = distinctSum A R p1122 := by
    exact relabel A R (by decide) ![2,0,1,3,4,5] ![1,2,0,3,4,5]
      ![0,1,2,3] ![0,1,2,3] (by decide) (by decide) (by decide)
  have e3 : distinctSum A R (merge p11112 3) = distinctSum A R p1113 := by
    exact relabel A R (by decide) ![3,0,1,2,4,5] ![1,2,3,0,4,5]
      ![0,1,2,3] ![0,1,2,3] (by decide) (by decide) (by decide)
  have h := step A R p11112
  rw [single hA R p11112 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p11112 + (distinctSum A R (merge p11112 0) + (distinctSum A R (merge p11112 1) + (distinctSum A R (merge p11112 2) + distinctSum A R (merge p11112 3)))) = _ at h
  linarith only [h, e0, e1, e2, e3]

private theorem reduce_111111 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R p111111 + (distinctSum A R p11112 +
      distinctSum A R p11112 +
      distinctSum A R p11112 +
      distinctSum A R p11112 +
      distinctSum A R p11112) = 0 := by
  have e0 : distinctSum A R (merge p111111 0) = distinctSum A R p11112 := by
    exact relabel A R (by decide) ![4,5,0,1,2,3] ![2,3,4,5,0,1]
      ![1,2,3,4,0] ![4,0,1,2,3] (by decide) (by decide) (by decide)
  have e1 : distinctSum A R (merge p111111 1) = distinctSum A R p11112 := by
    exact relabel A R (by decide) ![4,0,5,1,2,3] ![1,3,4,5,0,2]
      ![0,2,3,4,1] ![0,4,1,2,3] (by decide) (by decide) (by decide)
  have e2 : distinctSum A R (merge p111111 2) = distinctSum A R p11112 := by
    exact relabel A R (by decide) ![4,0,1,5,2,3] ![1,2,4,5,0,3]
      ![0,1,3,4,2] ![0,1,4,2,3] (by decide) (by decide) (by decide)
  have e3 : distinctSum A R (merge p111111 3) = distinctSum A R p11112 := by
    exact relabel A R (by decide) ![4,0,1,2,5,3] ![1,2,3,5,0,4]
      ![0,1,2,4,3] ![0,1,2,4,3] (by decide) (by decide) (by decide)
  have e4 : distinctSum A R (merge p111111 4) = distinctSum A R p11112 := by
    exact relabel A R (by decide) ![4,0,1,2,3,5] ![1,2,3,4,0,5]
      ![0,1,2,3,4] ![0,1,2,3,4] (by decide) (by decide) (by decide)
  have h := step A R p111111
  rw [single hA R p111111 (by decide) (by decide)] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change distinctSum A R p111111 + (distinctSum A R (merge p111111 0) + (distinctSum A R (merge p111111 1) + (distinctSum A R (merge p111111 2) + (distinctSum A R (merge p111111 3) + distinctSum A R (merge p111111 4))))) = _ at h
  linarith only [h, e0, e1, e2, e3, e4]

theorem distinct4 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R (id : Fin 4 → Fin 4) =
      3 * freeSum A R p22 - 6 * freeSum A R p4 := by
  rw [show (id : Fin 4 → Fin 4) = p1111 by funext i; fin_cases i <;> rfl]
  linarith only [one_block A R p4,
    reduce_22 hA R,
    reduce_13 hA R,
    reduce_112 hA R,
    reduce_1111 hA R]

theorem distinct5 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R (id : Fin 5 → Fin 5) =
      24 * freeSum A R p5 - 20 * freeSum A R p23 := by
  rw [show (id : Fin 5 → Fin 5) = p11111 by funext i; fin_cases i <;> rfl]
  linarith only [one_block A R p5,
    reduce_23 hA R,
    reduce_14 hA R,
    reduce_122 hA R,
    reduce_113 hA R,
    reduce_1112 hA R,
    reduce_11111 hA R]

theorem distinct6 (hA : DS A) (R : Fin 6 → Fin n) :
    distinctSum A R (id : Fin 6 → Fin 6) =
      -120 * freeSum A R p6 + 90 * freeSum A R p24 + 40 * freeSum A R p33 - 15 * freeSum A R p222 := by
  rw [show (id : Fin 6 → Fin 6) = p111111 by funext i; fin_cases i <;> rfl]
  linarith only [one_block A R p6,
    reduce_33 hA R,
    reduce_24 hA R,
    reduce_222 hA R,
    reduce_15 hA R,
    reduce_123 hA R,
    reduce_114 hA R,
    reduce_1122 hA R,
    reduce_1113 hA R,
    reduce_11112 hA R,
    reduce_111111 hA R]

end LihWang.WX02.SixReplay.Blocks
