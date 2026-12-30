import CollatzDeltaOne.Positive.RidgeAssembly
import CollatzDeltaOne.Positive.RidgeShort
import CollatzDeltaOne.Positive.RidgePrune

/-!
Remove possible collisions by discarding longer prefixes. The only modular
calculation used below is the 24 by 8 table in RidgeShort. The existence
of the source, prefix and visit families remains an external hypothesis.
-/
noncomputable section
namespace CollatzDeltaOne.Ridge
open Filter Topology Finset HarmonicLimit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def retained : ℝ := 1 - 3^7 / 2^24

def History.atIndex (h : History) (j : ℕ) := back h.endpoint h.sourceTime j

private theorem trajectory_add (x i j : ℕ) :
    trajectory x (i+j) = trajectory (trajectory x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, trajectory, ih, trajectory]

private theorem at_earlier (h : History) {j : ℕ}
    (hj : j ≤ h.prefixLen + 34743) :
    h.atIndex j = trajectory (h.atIndex (h.prefixLen+34743)) (h.prefixLen + 34743 - j) := by
  unfold History.atIndex back
  rw [← trajectory_add, show h.sourceTime - (h.prefixLen+34743) +
    (h.prefixLen+34743-j) = h.sourceTime-j by have := h.room; omega]

private theorem same_orbit {p q : History} (he : p.endpoint = q.endpoint) (j : ℕ) :
    p.atIndex j = q.atIndex j := by
  have ht := p.last
  rw [he] at ht
  have hs := last_unique ht q.last
  unfold History.atIndex
  rw [he, hs]

/-- At fixed source the length and value reached identify a prefix,
because the forward dynamics are deterministic. The chosen continuation
has one terminal t, independent of the visit. -/
structure Records {n : ℕ} (a : Families n 1) where
  len : ℕ → ℕ → ℕ
  z : ℕ → ℕ → ℕ
  path : Key → History
  distinct : Set.InjOn path ↑a.keys
  prefix_id : ∀ y ∈ a.S, ∀ i ∈ a.U y, ∀ j ∈ a.U y,
    len y i = len y j → z y i = z y j → i = j
  nonneg : ∀ y ∈ a.S, ∀ i ∈ a.U y, 0 ≤ a.b y i
  spec : ∀ i ∈ a.keys,
    let h := path i
    h.endpoint = a.x i ∧ h.atIndex 0 = i.1 ∧ h.prefixLen = len i.1 i.2.1 ∧
      h.atIndex h.prefixLen = z i.1 i.2.1 ∧
      h.atIndex (h.prefixLen+34743) = a.t i.1 i.2.1 ∧
      a.b i.1 i.2.1 = 3^h.prefixMarks / 2^h.prefixLen

namespace Records
variable {n : ℕ} {a : Families n 1} (s : Records a)

def conflict (y i j : ℕ) : Prop :=
  s.len y i < s.len y j ∧
    ∃ v w : ℕ, (⟨y,i,v⟩ : Key) ∈ a.keys ∧ (⟨y,j,w⟩ : Key) ∈ a.keys ∧
      a.x ⟨y,i,v⟩ = a.x ⟨y,j,w⟩

private theorem ratio (p q : History) (he : p.endpoint = q.endpoint)
    (hl : p.prefixLen < q.prefixLen) :
    24 < q.prefixLen - p.prefixLen ∧ q.prefixLen ≤ p.prefixLen + 34743 ∧
    (3:ℝ)^q.prefixMarks / 2^q.prefixLen ≤
      (3:ℝ)^p.prefixMarks / 2^p.prefixLen * (3^7 / 2^(q.prefixLen-p.prefixLen)) := by
  obtain ⟨hd,hb,_,hm⟩ := history_gap he hl
  refine ⟨hd,by omega,?_⟩
  rw [div_mul_div_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le hl.le]
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)

theorem charge_one {y i j : ℕ} (h : s.conflict y i j) :
    24 < s.len y j - s.len y i ∧
    s.z y j = trajectory (a.t y i) (s.len y i + 34743 - s.len y j) ∧
    a.b y j ≤ a.b y i * ((3:ℝ)^7 / 2^(s.len y j - s.len y i)) := by
  obtain ⟨hl,v,w,hv,hw,hx⟩ := h
  let p := s.path ⟨y,i,v⟩
  let q := s.path ⟨y,j,w⟩
  obtain ⟨hp,_,lp,_,tp,bp⟩ := s.spec _ hv
  obtain ⟨hq,_,lq,zq,_,bq⟩ := s.spec _ hw
  change p.prefixLen = s.len y i at lp
  change q.prefixLen = s.len y j at lq
  have he : p.endpoint = q.endpoint := hp.trans (hx.trans hq.symm)
  rw [← lp, ← lq] at hl ⊢
  obtain ⟨hd,hb,hr⟩ := ratio p q he hl
  refine ⟨hd,?_,?_⟩
  · change q.atIndex q.prefixLen = s.z y j at zq
    change p.atIndex (p.prefixLen+34743) = a.t y i at tp
    rw [← zq, same_orbit he.symm, at_earlier p (j := q.prefixLen) hb, tp]
  · exact bq.le.trans (hr.trans_eq (congrArg (fun b => b * _) bp.symm))

def kept (y : ℕ) := (a.U y).filter (fun j => ¬ ∃ i ∈ a.U y, s.conflict y i j)

theorem kept_sum (y : ℕ) (hy : y ∈ a.S) :
    retained ≤ (2:ℝ)^19797 * ∑ j ∈ s.kept y, a.b y j := by
  have hc : retained * (∑ i ∈ a.U y, a.b y i) ≤ ∑ j ∈ s.kept y, a.b y j := by
    refine prune_weight (a.U y) (a.b y) (s.conflict y) (s.nonneg y hy) ?_
    intro i hi
    refine ⟨fun j => s.len y j - s.len y i, ?_, ?_⟩
    · intro j hj k hk he
      obtain ⟨hj',hij⟩ := mem_filter.mp hj
      obtain ⟨hk',hik⟩ := mem_filter.mp hk
      have hl := hij.1
      have hr := hik.1
      change s.len y j - s.len y i = s.len y k - s.len y i at he
      have hlen : s.len y j = s.len y k := by omega
      apply s.prefix_id y hy j hj' k hk' hlen
      rw [(s.charge_one hij).2.1, (s.charge_one hik).2.1, hlen]
    · intro j _ hj
      exact ⟨(s.charge_one hj).1, (s.charge_one hj).2.2⟩
  have he := mul_le_mul_of_nonneg_left (a.prefix_mass y hy)
    (by norm_num [retained] : 0 ≤ retained)
  rw [mul_one, mul_left_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_left hc (by positivity))

def filtered : Families n retained where
  S := a.S
  U := s.kept
  V := a.V
  b := a.b
  t := a.t
  c := a.c
  x := a.x
  f := a.f
  fn := a.fn
  failure := a.failure
  supply := a.supply
  prefix_mass := s.kept_sum
  price_to_t y hy u hu := a.price_to_t y hy u (mem_filter.mp hu).1
  visit_mass y hy u hu := a.visit_mass y hy u (mem_filter.mp hu).1
  price_to_x y hy u hu := a.price_to_x y hy u (mem_filter.mp hu).1
  included y hy u hu := a.included y hy u (mem_filter.mp hu).1

private theorem kept_key {y i v : ℕ} (h : (⟨y,i,v⟩ : Key) ∈ s.filtered.keys) :
    (⟨y,i,v⟩ : Key) ∈ a.keys ∧ i ∈ a.U y ∧ ¬ ∃ j ∈ a.U y, s.conflict y j i := by
  obtain ⟨hy,hiv⟩ := mem_sigma.mp h
  obtain ⟨hi,hv⟩ := mem_sigma.mp hiv
  obtain ⟨hu,hn⟩ := mem_filter.mp hi
  exact ⟨mem_sigma.mpr ⟨hy,mem_sigma.mpr ⟨hu,hv⟩⟩,hu,hn⟩

theorem filtered_injective : Set.InjOn s.filtered.x ↑s.filtered.keys := by
  rintro ⟨y,i,v⟩ hi ⟨z,j,w⟩ hj hx
  obtain ⟨hp,hu,hn⟩ := s.kept_key hi
  obtain ⟨hq,hv,hm⟩ := s.kept_key hj
  obtain ⟨hep,hyp,_,_⟩ := s.spec _ hp
  obtain ⟨heq,hyq,_,_⟩ := s.spec _ hq
  have he := hep.trans (hx.trans heq.symm)
  have hy : y = z := hyp.symm.trans ((same_orbit he 0).trans hyq)
  subst z
  apply s.distinct hp hq
  apply history_eq he
  have h₁ : (s.path ⟨y,i,v⟩).prefixLen = s.len y i := (s.spec _ hp).2.2.1
  have h₂ : (s.path ⟨y,j,w⟩).prefixLen = s.len y j := (s.spec _ hq).2.2.1
  rw [h₁,h₂]
  rcases lt_trichotomy (s.len y i) (s.len y j) with h | h | h
  · exact (hm ⟨i,hu,h,v,w,hp,hq,hx⟩).elim
  · exact h
  · exact (hn ⟨j,hv,h,w,v,hq,hp,hx.symm⟩).elim

theorem score (s : Records a) :
    3 * (6874/1000) ≤ (2:ℝ)^54590 * oddMass n := by
  refine s.filtered.estimate_at (by norm_num [retained]) ?_ s.filtered_injective
  calc
    (6874:ℝ)/1000 ≤ retained * (4.48868 * (3^531/2^841)) := by norm_num [retained]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (source_mass s.filtered.fn s.filtered.failure) (by positivity))
      (by norm_num [retained])

end Records

theorem improved_of_construction
    (h : ∀ᶠ n : ℕ in atTop, ∃ a : Families n 1, Nonempty (Records a)) :
    ∃ δ : ℝ, 45 / (2:ℝ)^54590 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,hd,hu,ht⟩ := CollatzDeltaOne.Positive.Trimmed.main
  refine ⟨δ,?_,hu,ht⟩
  let D := (2:ℝ)^54590
  have hp : 0 < D := by unfold D; positivity
  have hb : ∀ᶠ n : ℕ in atTop, 3 * (6874/1000) ≤ D * harm H (399999*n) (1000000*n) := by
    filter_upwards [h] with n hn
    obtain ⟨a,⟨s⟩⟩ := hn
    exact (Records.score s).trans (mul_le_mul_of_nonneg_left (oddMass_le n) hp.le)
  have hmax := (from_window hp hd.le (odd_limit ht) hb).trans
    (mul_le_mul_of_nonneg_left width_bound (by positivity : 0 ≤ D * (δ/2)))
  apply (div_lt_iff₀ hp).mpr
  linarith only [hmax]

#print axioms Records.filtered_injective
#print axioms Records.score
#print axioms improved_of_construction
end CollatzDeltaOne.Ridge
end
