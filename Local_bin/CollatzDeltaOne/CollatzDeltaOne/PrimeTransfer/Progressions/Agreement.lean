import CollatzDeltaOne.PrimeTransfer.Progressions.Progression

/-! Finite orbit tests on one fixed progression. Different starting
points can reach the same value at different shortcut times. -/
namespace CollatzDeltaOne.PrimeTransfer.Progressions
open CollatzAP CollatzDensity Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000

def trail (n T : ℕ) := (range (T+1)).image fun i => orbit i n

def missing (m b X y T : ℕ) := (range X).filter fun t =>
  trail (m*t+b) T ∩ trail y T = ∅

def check (m b k X y T : ℕ) : Bool :=
  decide (k ≤ X ∧ k * (missing m b X y T).card < X)

def Certificates (m b : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ X y T, check m b k X y T = true

lemma omitted {m b X y T t : ℕ} (ht : t < X) (hn : ¬Meets (m*t+b) y) :
    t ∈ missing m b X y T := by
  refine mem_filter.mpr ⟨mem_range.mpr ht,?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hl,hr⟩ := mem_inter.mp hz
  obtain ⟨i,_,he⟩ := mem_image.mp hl
  obtain ⟨j,_,hf⟩ := mem_image.mp hr
  exact hn ⟨i,j,he.trans hf.symm⟩

lemma many_omitted {p : ℕ → Prop} (hp : DensityCounts.PositiveLower p)
    (m b : ℕ) : ∃ c N : ℕ, 0 < c ∧ ∀ X ≥ N, ∀ y T : ℕ,
    (∀ t, p t → ¬Meets (m*t+b) y) → X ≤ c * (missing m b X y T).card := by
  obtain ⟨c,hc,N,hN⟩ := hp
  refine ⟨c,N,hc,?_⟩
  intro X hx y T hy
  refine (hN X hx).trans (Nat.mul_le_mul_left c ?_)
  rw [DensityCounts.count, ← List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)]
  apply card_le_card
  intro t ht
  obtain ⟨hu,hp⟩ := (DensityCounts.mem_members _ _ _).mp (List.mem_toFinset.mp ht)
  exact omitted hu (hy t hp)

/-- If even one start fails, no choice of anchor or time budget can
avoid a positive fraction of omissions on any fixed progression. -/
theorem obstruction {n : ℕ} (hn : Bad n) (m b : ℕ) (hm : 0 < m) :
    ∃ c N : ℕ, 0 < c ∧ ∀ X ≥ N, ∀ y T : ℕ, X ≤ c * (missing m b X y T).card := by
  obtain ⟨c,N,hc,h⟩ := many_omitted (successes m b hm) m b
  obtain ⟨d,M,_,g⟩ := many_omitted (failures hn m b hm) m b
  refine ⟨c+d,N+M,by omega,?_⟩
  intro X hx y T
  by_cases hy : Terminates y
  · exact (g X (by omega) y T (fun _ ht he => ht (terminates_of_meets he hy))).trans
      (Nat.mul_le_mul_right _ (by omega))
  · exact (h X (by omega) y T (fun _ ht he =>
      hy (terminates_of_meets (meets_symm he) ht))).trans (Nat.mul_le_mul_right _ (by omega))

lemma common_time (h : OrdinaryCollatz) (m b : ℕ) (hb : 0 < b) (X : ℕ) :
    ∃ T : ℕ, ∀ t < X, 1 ∈ trail (m*t+b) T := by
  have hx (t : ℕ) : Terminates (m*t+b) := collatz_iff_ordinary.mpr h _ (by positivity)
  unfold Terminates at hx
  choose i hi using hx
  refine ⟨(range X).sup i,?_⟩
  intro t ht
  exact mem_image.mpr ⟨i t,mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := i)
    (mem_range.mpr ht))),hi t⟩

lemma none_missing {m b X y T : ℕ} (hy : 1 ∈ trail y T)
    (h : ∀ t < X, 1 ∈ trail (m*t+b) T) : missing m b X y T = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  have hi := mem_inter.mpr ⟨h t (mem_range.mp ht),hy⟩
  rw [he] at hi
  exact notMem_empty _ hi

theorem single_iff (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    Certificates m b ↔ OrdinaryCollatz := by
  constructor
  · intro h n hn
    by_contra hf
    have hbad : Bad n := ⟨hn, fun ht => hf ((terminates_iff_ordinary n).mp ht)⟩
    obtain ⟨c,N,hc,hN⟩ := obstruction hbad m b hm
    obtain ⟨X,y,T,hx⟩ := h (c+N) (by omega)
    rw [check,decide_eq_true_eq] at hx
    exact (not_lt_of_ge ((hN X (by omega) y T).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right c N)))) hx.2
  · intro h k hk
    obtain ⟨T,ht⟩ := common_time h m b hb k
    have h1 : 1 ∈ trail 1 T := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    exact ⟨k,1,T,by simp [check,none_missing h1 ht,show 0 < k by omega]⟩

/-- Count ordered pairs whose two finite trails are disjoint. -/
def apart (m b X T : ℕ) := ∑ t ∈ range X, (missing m b X (m*t+b) T).card

def pairCheck (m b k X T : ℕ) : Bool :=
  decide (k ≤ X ∧ k * apart m b X T < X^2)

def Pairs (m b : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ X T, pairCheck m b k X T = true

theorem pairs_iff (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    Pairs m b ↔ OrdinaryCollatz := by
  constructor
  · intro h
    apply (single_iff m b hm hb).mp
    intro k hk
    obtain ⟨X,T,ht⟩ := h k hk
    rw [pairCheck,decide_eq_true_eq] at ht
    by_contra! hno
    have hu : ∑ _t ∈ range X, X ≤ k * apart m b X T := by
      rw [apart,mul_sum]
      apply sum_le_sum
      intro t _
      have hh := hno X (m*t+b) T
      rw [check] at hh
      by_contra! hh'
      exact (by simpa [ht.1,hh'] using hh : False)
    rw [sum_const,card_range,smul_eq_mul,← pow_two] at hu
    exact (not_lt_of_ge hu) ht.2
  · intro h k hk
    obtain ⟨T,ht⟩ := common_time h m b hb k
    have he : apart m b k T = 0 := by
      apply sum_eq_zero
      intro t hh
      rw [none_missing (ht t (mem_range.mp hh)) ht,card_empty]
    refine ⟨k,T,?_⟩
    rw [pairCheck,decide_eq_true_eq,he,mul_zero]
    exact ⟨le_rfl,by positivity⟩

theorem density_iff_pairs (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    Tendsto share atTop (𝓝 1) ↔ Pairs m b :=
  Component.ordinary_iff.trans (pairs_iff m b hm hb).symm

#print axioms obstruction
#print axioms single_iff
#print axioms density_iff_pairs
end CollatzDeltaOne.PrimeTransfer.Progressions
