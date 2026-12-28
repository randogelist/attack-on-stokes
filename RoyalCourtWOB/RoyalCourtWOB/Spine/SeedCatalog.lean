import RoyalCourtWOB.Spine.FiniteSeeds

/-!
Recover all closed-layer codes from their canonical paired outputs on
eventually-zero inputs. A failure at a digit has a natural-number label.
The first projection detects failures, and the second discards the raw
trace after a complement. No cutoff or resampling family is required.
-/
namespace RoyalCourtWOB.Codes

open Fusion FiniteRoute
set_option autoImplicit false
noncomputable section

universe u

/-- A trace determines exactly the codes of the cylinders it meets. -/
def seedDigits (tr : ℕ → Vertex) : Set ℕ :=
  {n | ∃ m, ∃ c : Cell, Encodable.encode c = n ∧ tr m ∈ body c}

private def wrapPair (a : Vertex) (e : Edge) : Vertex :=
  pairVertex (pairVertex a e.1) (pairVertex a e.2)

private theorem pair_unpack_seed (z : Vertex) :
    pairVertex (unpackEdge z).1 (unpackEdge z).2 = z := by
  funext n
  change (if n % 2 = 0 then z (2 * (n / 2)) else z (2 * (n / 2) + 1)) = z n
  split <;> congr 1 <;> omega

private theorem wrap_restore (z a : Vertex)
    (h₁ : fiberKey (unpackEdge z).1 = a) (h₂ : fiberKey (unpackEdge z).2 = a) :
    wrapPair a (fiberEdge (unpackEdge z)) = z := by
  have restore (v : Vertex) (h : fiberKey v = a) :
      pairVertex a (fiberArg v) = v := by
    rw [← h]
    exact pair_unpack_seed v
  unfold wrapPair fiberEdge
  exact (congrArg₂ pairVertex (restore _ h₁) (restore _ h₂)).trans (pair_unpack_seed z)

private theorem pair_trunc {d : ℕ} {x x' y y' : Vertex}
    (hx : trunc d x = trunc d x') (hy : trunc d y = trunc d y') :
    trunc d (pairVertex x y) = trunc d (pairVertex x' y') := by
  funext j
  have hj : j.val / 2 < d := lt_of_le_of_lt (Nat.div_le_self _ _) j.isLt
  have h₁ : x (j.val / 2) = x' (j.val / 2) := congrFun hx ⟨_, hj⟩
  have h₂ : y (j.val / 2) = y' (j.val / 2) := congrFun hy ⟨_, hj⟩
  change pairVertex x y j.val = pairVertex x' y' j.val
  simp only [pairVertex, h₁, h₂]

private theorem wrap_trunc (a : Vertex) (d : ℕ) {e f : Edge}
    (h : record d e = record d f) :
    trunc d (wrapPair a e) = trunc d (wrapPair a f) := by
  have ha : trunc d a = trunc d a := rfl
  have h₁ : trunc d e.1 = trunc d f.1 := congrArg Prod.fst h
  have h₂ : trunc d e.2 = trunc d f.2 := congrArg Prod.snd h
  exact pair_trunc (pair_trunc ha h₁) (pair_trunc ha h₂)

variable {ι : Type u} [LinearOrder ι] (books : Vertex → TreeBook ι)

def layerSeeds (a : Vertex) (i : ι) (m : ℕ) : Vertex :=
  wrapPair a ((books a).pairAt i (TreeBook.seedAt m))

theorem layerSeed_mem (a : Vertex) (i : ι) (m : ℕ) :
    layerSeeds books a i m ∈ layerBody books a i := by
  let e := (books a).pairAt i (TreeBook.seedAt m)
  have he : ((books a).built i).edge e :=
    ((books a).edge_iff_pair i e).mpr ⟨TreeBook.seedAt m, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [layerSeeds, wrapPair, fiberKey, unpack_pair]
  · simp only [layerSeeds, wrapPair, fiberKey, unpack_pair]
  · simpa only [layerSeeds, wrapPair, fiberEdge, fiberArg, unpack_pair, e] using he

theorem seedDigits_layer (a : Vertex) (i : ι) :
    seedDigits (layerSeeds books a i) = cylinderCode (layerBody books a i) := by
  ext n
  constructor
  · rintro ⟨m, c, hc, hm⟩
    exact ⟨c, hc, _, layerSeed_mem books a i m, hm⟩
  · rintro ⟨c, hc, z, hz, hb⟩
    obtain ⟨m, hm⟩ := (books a).seed_record i c.1 (fiberEdge (unpackEdge z)) hz.2.2
    have he := wrap_trunc a c.1 hm
    rw [wrap_restore z a hz.1 hz.2.1] at he
    exact ⟨m, c, hc, (show c.2 = trunc c.1 z from hb).trans he.symm⟩

theorem layerCatalog_iff_traces (tr : Vertex → ι → ℕ → Vertex)
    (agree : ∀ a i m, tr a i m = layerSeeds books a i m) (s : Set ℕ) :
    layerCatalog books s ↔ ∃ a i, seedDigits (tr a i) = s := by
  have eq (a : Vertex) (i : ι) :
      seedDigits (tr a i) = cylinderCode (layerBody books a i) := by
    rw [show tr a i = layerSeeds books a i from funext (agree a i)]
    exact seedDigits_layer books a i
  constructor
  · rintro ⟨T, ⟨a, i, rfl⟩, hT⟩
    exact ⟨a, i, (eq a i).trans hT⟩
  · rintro ⟨a, i, h⟩
    exact ⟨layerBody books a i, ⟨a, i, rfl⟩, (eq a i).symm.trans h⟩

/-- The leading zero reserves a nonmember for unused witness rows. -/
def packSeeds (tr : ℕ → Vertex) : Vertex
  | 0 => false
  | q + 1 => tr (Nat.unpair q).1 (Nat.unpair q).2

def seedRow (r : Vertex) (m : ℕ) : Vertex := fun j => r (Nat.pair m j + 1)

theorem row_packSeeds (tr : ℕ → Vertex) (m : ℕ) :
    seedRow (packSeeds tr) m = tr m := by
  funext j
  simp only [seedRow, packSeeds, Nat.unpair_pair]

def seedCatalog : Family :=
  fun s => ∃ a i, vertexCode (packSeeds (layerSeeds books a i)) = s

theorem seedCatalog_misses : ¬ seedCatalog books (vertexCode (fun _ => true)) := by
  rintro ⟨a, i, he⟩
  have h : false = true := congrFun (vertexCode_injective he) 0
  cases h

namespace SeedCheck

def hit (r : Vertex) (n m : ℕ) : Prop :=
  ∃ c : Cell, Encodable.encode c = n ∧ seedRow r m ∈ body c

theorem hit_pack (tr : ℕ → Vertex) (n : ℕ) :
    (∃ m, hit (packSeeds tr) n m) ↔ n ∈ seedDigits tr := by
  simp only [hit, row_packSeeds, seedDigits, Set.mem_setOf_eq]

/-- Every coded row has a finite address bound for each prefix length. -/
private theorem address_bound (m d : ℕ) :
    ∃ b : ℕ, ∀ j < d, 2 * (Nat.pair m j + 1) + 1 < b := by
  induction d with
  | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ d ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (2 * (Nat.pair m d + 1) + 2), ?_⟩
    intro j hj
    by_cases h : j = d
    · subst j
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    · exact lt_of_lt_of_le (hb j (by omega)) (le_max_left _ _)

private theorem hit_window (n m : ℕ) :
    ∃ b : ℕ, ∀ z z' : Vertex, (∀ j < b, z j = z' j) →
      (hit (unpackEdge z).2 n m ↔ hit (unpackEdge z').2 n m) := by
  by_cases hn : ∃ c : Cell, Encodable.encode c = n
  · obtain ⟨c, hc⟩ := hn
    obtain ⟨b, hb⟩ := address_bound m c.1
    refine ⟨b, ?_⟩
    intro z z' hz
    have ht : trunc c.1 (seedRow (unpackEdge z).2 m) =
        trunc c.1 (seedRow (unpackEdge z').2 m) := by
      funext j
      exact hz _ (hb j.val j.isLt)
    constructor
    · rintro ⟨e, he, hm⟩
      have hh := Encodable.encode_injective (he.trans hc.symm)
      subst e
      exact ⟨c, hc, (show c.2 = trunc c.1 (seedRow (unpackEdge z).2 m) from hm).trans ht⟩
    · rintro ⟨e, he, hm⟩
      have hh := Encodable.encode_injective (he.trans hc.symm)
      subst e
      exact ⟨c, hc, (show c.2 = trunc c.1 (seedRow (unpackEdge z').2 m) from hm).trans ht.symm⟩
  · refine ⟨0, ?_⟩
    intro z z' _
    constructor <;> rintro ⟨c, hc, _⟩ <;> exact (hn ⟨c, hc⟩).elim

/-- Arity one checks absence from the raw catalog. An arity q+2
names a digit n and an index m. A false positive misses every seed t.
A false negative is witnessed by the single seed m. -/
def fault (x r : Vertex) (n m t : ℕ) : Prop :=
  (x n = true ∧ ¬ hit r n t) ∨ (x n ≠ true ∧ hit r n m)

def reject : DigitTest
  | 0, _, _, _ => False
  | 1, t, z, y => (unpackEdge z).2 t = y 0 t
  | q + 2, t, z, _ => fault (unpackEdge z).1 (unpackEdge z).2
      (Nat.unpair q).1 (Nat.unpair q).2 t

theorem reject_window : Windowed reject := by
  intro k t
  match k with
  | 0 => exact ⟨0, fun _ _ _ _ _ _ => Iff.rfl⟩
  | 1 =>
    refine ⟨2*t + 2, ?_⟩
    intro z z' y y' hz hy
    change z (2*t+1) = y 0 t ↔ z' (2*t+1) = y' 0 t
    rw [hz (2*t+1) (by omega), hy 0 (by omega) t (by omega)]
  | q + 2 =>
    let n := (Nat.unpair q).1
    let m := (Nat.unpair q).2
    obtain ⟨b, hb⟩ := hit_window n t
    obtain ⟨c, hc⟩ := hit_window n m
    refine ⟨2*n + b + c + 1, ?_⟩
    intro z z' y y' hz _
    have he : (unpackEdge z).1 n = (unpackEdge z').1 n := hz (2*n) (by omega)
    have ht := hb z z' (fun j hj => hz j (by omega))
    have hm := hc z z' (fun j hj => hz j (by omega))
    change fault (unpackEdge z).1 (unpackEdge z).2 n m t ↔
      fault (unpackEdge z').1 (unpackEdge z').2 n m t
    unfold fault
    rw [he, ht, hm]

def digitsMatch (x r : Vertex) : Prop :=
  ∀ n, x n = true ↔ ∃ m, hit r n m

theorem no_fault (x r : Vertex) :
    digitsMatch x r ↔ ¬ ∃ n m, ∀ t, fault x r n m t := by
  constructor
  · rintro h ⟨n, m, hf⟩
    by_cases hn : x n = true
    · obtain ⟨t, ht⟩ := (h n).mp hn
      rcases hf t with hbad | hbad
      · exact hbad.2 ht
      · exact hbad.1 hn
    · rcases hf 0 with hbad | hbad
      · exact hn hbad.1
      · exact hn ((h n).mpr ⟨m, hbad.2⟩)
  · intro h n
    constructor
    · intro hn
      by_contra hno
      exact h ⟨n, 0, fun t => Or.inl ⟨hn, fun ht => hno ⟨t, ht⟩⟩⟩
    · rintro ⟨m, hm⟩
      by_contra hn
      exact h ⟨n, m, fun _ => Or.inr ⟨hn, hm⟩⟩

def output : DigitTest := fun k n x y => k = 1 ∧ x n = (unpackEdge (y 0)).1 n

theorem output_window : Windowed output := by
  intro k n
  refine ⟨2*n + 1, ?_⟩
  intro x x' y y' hx hy
  change (k = 1 ∧ x n = y 0 (2*n)) ↔ (k = 1 ∧ x' n = y' 0 (2*n))
  rw [hx n (by omega), hy 0 (by omega) (2*n) (by omega)]

end SeedCheck

/-- The family of correct output/trace pairs is the complement of the
one projection detecting absent or erroneous traces. -/
def validSeedPairs (A : Family) : Family :=
  fun s => ¬ projectFamily (fun t => ¬ A t) SeedCheck.reject s

def catalogFromSeeds (A : Family) : Family :=
  projectFamily (validSeedPairs A) SeedCheck.output

open SeedCheck

theorem validSeedPairs_iff (A : Family) (miss : ¬ A (vertexCode (fun _ => true)))
    (z : Vertex) :
    validSeedPairs A (vertexCode z) ↔
      A (vertexCode (unpackEdge z).2) ∧ digitsMatch (unpackEdge z).1 (unpackEdge z).2 := by
  constructor
  · intro h
    constructor
    · by_contra ha
      exact h ⟨z, 1, fun _ => (unpackEdge z).2, rfl, fun _ _ => ha, fun _ => rfl⟩
    · apply (no_fault _ _).mpr
      rintro ⟨n, m, hf⟩
      apply h
      refine ⟨z, Nat.pair n m + 2, fun _ _ => true, rfl, fun _ _ => miss, ?_⟩
      intro t
      simp only [reject, Nat.unpair_pair]
      exact hf t
  · rintro ⟨ha, hd⟩ ⟨w, k, y, he, hy, hp⟩
    have hw := vertexCode_injective he
    subst w
    cases k with
    | zero => exact hp 0
    | succ k =>
      cases k with
      | zero =>
        have hr : (unpackEdge z).2 = y 0 := funext (fun t => hp t)
        rw [hr] at ha
        exact hy 0 (by omega) ha
      | succ q =>
        exact (no_fault _ _).mp hd ⟨(Nat.unpair q).1, (Nat.unpair q).2, hp⟩

/-- Two projections and two relative complements, with tests independent
of both the family and the collection of books. -/
theorem project_seeds :
    catalogFromSeeds (seedCatalog books) = layerCatalog books := by
  funext s
  apply propext
  rw [layerCatalog_iff_traces books (layerSeeds books) (fun _ _ _ => rfl) s]
  constructor
  · rintro ⟨x, k, y, hx, hy, hp⟩
    have hk : k = 1 := (hp 0).1
    obtain ⟨ha, hd⟩ :=
      (validSeedPairs_iff _ (seedCatalog_misses books) (y 0)).mp (hy 0 (by omega))
    obtain ⟨a, i, hi⟩ := ha
    have hr := vertexCode_injective hi
    have he : x = (unpackEdge (y 0)).1 := funext (fun n => (hp n).2)
    rw [← he, ← hr] at hd
    refine ⟨a, i, ?_⟩
    rw [← hx]
    ext n
    exact (hit_pack (layerSeeds books a i) n).symm.trans (hd n).symm
  · rintro ⟨a, i, rfl⟩
    let tr := layerSeeds books a i
    let x := wordOf (seedDigits tr)
    let z := pairVertex x (packSeeds tr)
    refine ⟨x, 1, fun _ => z, code_word _, ?_, ?_⟩
    · intro j _
      apply (validSeedPairs_iff _ (seedCatalog_misses books) z).mpr
      rw [show unpackEdge z = (x, packSeeds tr) from unpack_pair _ _]
      refine ⟨⟨a, i, rfl⟩, ?_⟩
      intro n
      change n ∈ vertexCode (wordOf (seedDigits tr)) ↔ ∃ m, hit (packSeeds tr) n m
      rw [code_word]
      exact (hit_pack tr n).symm
    · intro n
      refine ⟨rfl, ?_⟩
      change x n = (unpackEdge z).1 n
      rw [show unpackEdge z = (x, packSeeds tr) from unpack_pair _ _]

theorem class_layers_of_seeds {M : Z → Prop} (h : ProjectionClosed M)
    (hc : ∀ F : Family, M (familyCode F) → M (familyCode (fun s => ¬ F s)))
    (codes : M (familyCode (seedCatalog books))) :
    M (familyCode (layerCatalog books)) := by
  rw [← project_seeds books]
  have hm := h _ _ (hc _ codes) reject_window
  exact h _ _ (hc _ hm) output_window

/-! A trace family need not carry the book indices or the stage keys. -/

def RepresentsSeeds (F : (ℕ → Vertex) → Prop) : Prop :=
  ∀ tr, F tr ↔ ∃ a i, ∀ m, tr m = layerSeeds books a i m

def traceCodes (F : (ℕ → Vertex) → Prop) : Family :=
  fun s => ∃ tr, F tr ∧ vertexCode (packSeeds tr) = s

theorem traceCodes_eq {F : (ℕ → Vertex) → Prop} (h : RepresentsSeeds books F) :
    traceCodes F = seedCatalog books := by
  funext s
  apply propext
  constructor
  · rintro ⟨tr, ht, he⟩
    obtain ⟨a, i, ha⟩ := (h tr).mp ht
    rw [funext ha] at he
    exact ⟨a, i, he⟩
  · rintro ⟨a, i, he⟩
    exact ⟨layerSeeds books a i, (h _).mpr ⟨a, i, fun _ => rfl⟩, he⟩

theorem layerCatalog_iff_trace_family {F : (ℕ → Vertex) → Prop}
    (h : RepresentsSeeds books F) (s : Set ℕ) :
    layerCatalog books s ↔ ∃ tr, F tr ∧ seedDigits tr = s := by
  rw [layerCatalog_iff_traces books (layerSeeds books) (fun _ _ _ => rfl) s]
  constructor
  · rintro ⟨a, i, he⟩
    exact ⟨layerSeeds books a i, (h _).mpr ⟨a, i, fun _ => rfl⟩, he⟩
  · rintro ⟨tr, ht, he⟩
    obtain ⟨a, i, ha⟩ := (h tr).mp ht
    rw [funext ha] at he
    exact ⟨a, i, he⟩

end
end RoyalCourtWOB.Codes
