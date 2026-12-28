import RoyalCourtWOB.Spine.FiniteSeeds

/-!
The minimal cutoff is dispensable. Checking every finite initial segment
at the same width gives an equivalent predicate using only evaluations
of the endpoint maps on eventually-zero inputs.
-/
namespace RoyalCourtWOB

set_option autoImplicit false
noncomputable section

universe u

namespace FiniteRoute

variable {ι : Type u} {t s : Tables ι}

def RowSub (t s : Tables ι) (d : ℕ) (i : ι) : Prop :=
  ∀ w ∈ t i d, w ∈ s i d

theorem route_sub (d : ℕ) (p : List (ι × Bool)) (x y : Word d)
    (ht : ∀ j ∈ p, RowSub t s d j.1)
    (h : route t d p x y = true) : route s d p x y = true := by
  induction p generalizing y with
  | nil => exact h
  | cons j p ih =>
    rw [route, List.any_eq_true] at h ⊢
    obtain ⟨e,he,hb⟩ := h
    refine ⟨e, ht j (by simp) e he, ?_⟩
    rw [Bool.and_eq_true] at hb ⊢
    exact ⟨hb.1, ih _ (fun k hk => ht k (List.mem_cons.mpr (Or.inr hk))) hb.2⟩

theorem conflict_sub (i : ι) (a b : Bool) (p : List (ι × Bool)) (d : ℕ) (k : Fin d)
    (hi : RowSub t s d i) (hp : ∀ j ∈ p, RowSub t s d j.1)
    (h : conflict t i a b p d k = true) : conflict s i a b p d k = true := by
  rw [conflict, List.any_eq_true] at h ⊢
  obtain ⟨e,he,hb⟩ := h
  obtain ⟨f,hf,hr⟩ := List.any_eq_true.mp hb
  refine ⟨e, hi e he, List.any_eq_true.mpr ⟨f, hi f hf, ?_⟩⟩
  rw [Bool.and_eq_true] at hr ⊢
  exact ⟨hr.1, route_sub d p _ _ hp hr.2⟩

end FiniteRoute

namespace TreeBook

open FiniteRoute

variable {ι : Type u} [LinearOrder ι] (B : TreeBook ι)

def initialTable (n : ℕ) : Tables ι := fun i d => B.row i d n

theorem initial_sub (n d : ℕ) (i : ι) :
    RowSub (B.initialTable n) B.seedTables d i := by
  intro w hw
  obtain ⟨m,_,he⟩ := (B.mem_row i d n w).mp hw
  exact (B.seeds_accurate i d w).mpr
    ⟨B.pairAt i (seedAt m), (B.edge_iff_pair i _).mpr ⟨seedAt m,rfl⟩, he⟩

theorem sub_initial (n d : ℕ) (i : ι) (hn : B.cutoff i d ≤ n) :
    RowSub B.seedTables (B.initialTable n) d i := by
  intro w hw
  obtain ⟨m,hm,he⟩ := (B.mem_row i d (B.cutoff i d) w).mp hw
  exact (B.mem_row i d n w).mpr ⟨m,lt_of_lt_of_le hm hn,he⟩

theorem path_bound (p : List (ι × Bool)) (d : ℕ) :
    ∃ k : ℕ, ∀ j ∈ p, B.cutoff j.1 d ≤ k := by
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons j p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨max (B.cutoff j.1 d) k, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl | h
    · exact le_max_left _ _
    · exact le_trans (hk l h) (le_max_right _ _)

theorem no_conflict_iff (i : ι) (a b : Bool) (p : List (ι × Bool)) (d : ℕ) (k : Fin d) :
    conflict B.seedTables i a b p d k = false ↔
      ∀ n, conflict (B.initialTable n) i a b p d k = false := by
  constructor
  · intro h n
    cases he : conflict (B.initialTable n) i a b p d k with
    | false => rfl
    | true =>
      have bad := conflict_sub i a b p d k (B.initial_sub n d i)
        (fun j _ => B.initial_sub n d j.1) he
      rw [h] at bad
      cases bad
  · intro h
    obtain ⟨m,hm⟩ := B.path_bound p d
    let n := max (B.cutoff i d) m
    cases he : conflict B.seedTables i a b p d k with
    | false => rfl
    | true =>
      have bad := conflict_sub i a b p d k (B.sub_initial n d i (le_max_left _ _))
        (fun j hj => B.sub_initial n d j.1 (le_trans (hm j hj) (le_max_right _ _))) he
      rw [h n] at bad
      cases bad

theorem width_all_iff (i : ι) (m d : ℕ) :
    widthOK B.enumeration B.seedTables i m d = true ↔
      ∀ n, widthOK B.enumeration (B.initialTable n) i m d = true := by
  unfold widthOK
  cases h : (Encodable.decode m : Option Job) with
  | none => simp
  | some job =>
    rcases job with ⟨a,b,p,k⟩
    by_cases hk : k < d
    · simpa [hk] using B.no_conflict_iff i a b (expand B.enumeration i p) d ⟨k,hk⟩
    · simp [hk]

theorem uniform_width :
    ∀ i, ∀ m : ℕ, ∃ d : ℕ, ∀ n : ℕ,
      widthOK B.enumeration (B.initialTable n) i m d = true := by
  intro i m
  obtain ⟨d,hd⟩ := B.seed_exclusion i m
  exact ⟨d,(B.width_all_iff i m d).mp hd⟩

end TreeBook
end
end RoyalCourtWOB
