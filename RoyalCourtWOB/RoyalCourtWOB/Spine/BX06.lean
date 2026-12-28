import RoyalCourtWOB.Spine.MapTraces

/-!
BX06. A numerical test for each rectangle used by the actual least-code
matching algorithm. At a fixed precision only the two input samples and
the projected word tables are used. Compactness passes from all precisions
to one exact path. This module works in the ambient type theory. It does
not assume that a ground tree has no new branches.
-/
namespace RoyalCourtWOB.ProductModel.Matching

open Codes Fusion FiniteRoute LayerRoute PathTest TreeBook
set_option autoImplicit false
noncomputable section

variable {A : ℕ → LayerCode} {g : Vertex → Vertex} {tab : Tables ℕ}

def pushWitness (e : Edge) (w : ℕ → Edge) : ℕ → Edge
  | 0 => e
  | n+1 => w n

theorem trace_iff_run (p : RouteWord) (x y : Vertex) :
    (x,y) ∈ traceSet A p ↔ ∃ w, run A Eq p w x y := by
  induction p generalizing y with
  | nil =>
    exact ⟨fun h => ⟨fun _ => (x,x),h⟩,fun h => h.elim (fun _ hw => hw)⟩
  | cons j p ih =>
    rw [mem_cons]
    constructor
    · rintro ⟨e,he,hp,hy⟩
      obtain ⟨w,hw⟩ := (ih _).mp hp
      exact ⟨pushWitness e w,he,hy,hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨w 0,hw.1,(ih _).mpr ⟨fun k => w (k+1),hw.2.2⟩,hw.2.1⟩

abbrev PathSpace := Edge × (ℕ → Edge)

private theorem side_cont (b : Bool) {f : PathSpace → Edge} (hf : Continuous f) :
    Continuous (fun t => pin b (f t)) := by
  cases b
  · exact hf.fst
  · exact hf.snd

private theorem eq_window_closed (n : ℕ) {x y : PathSpace → Vertex}
    (hx : Continuous x) (hy : Continuous y) :
    IsClosed {t | agree n (x t) (y t)} := by
  induction n with
  | zero => exact isClosed_univ
  | succ n ih =>
    exact ih.inter (isClosed_eq ((continuous_apply n).comp hx) ((continuous_apply n).comp hy))

private theorem path_closed (ha : ClosedLayers A) (n : ℕ) (p : RouteWord) :
    ∀ (w : PathSpace → ℕ → Edge) (x y : PathSpace → Vertex),
      (∀ k, Continuous (fun t => w t k)) → Continuous x → Continuous y →
      IsClosed {t | run A (agree n) p (w t) (x t) (y t)} := by
  induction p with
  | nil =>
    intro w x y hw hx hy
    exact eq_window_closed n hx hy
  | cons j p ih =>
    intro w x y hw hx hy
    have ht := ih (fun t k => w t (k+1)) x (fun t => pin (!j.2) (w t 0))
      (fun k => hw (k+1)) hx (side_cont (!j.2) (hw 0))
    exact ((ha j.1).preimage (hw 0)).inter
      ((eq_window_closed n (side_cont j.2 (hw 0)) hy).inter ht)

def window (A : ℕ → LayerCode) (g : Vertex → Vertex)
    (p : RouteWord) (c e : Cell) (d : ℕ) : Set PathSpace :=
  {z | z.1.1 ∈ body c ∧ z.1.2 ∈ body e ∧
    run A (agree d) p z.2 (g z.1.1) (g z.1.2)}

theorem window_closed (ha : ClosedLayers A) (hg : Continuous g)
    (p : RouteWord) (c e : Cell) (d : ℕ) : IsClosed (window A g p c e d) := by
  have hx : Continuous (fun z : PathSpace => z.1.1) := continuous_fst.fst
  have hy : Continuous (fun z : PathSpace => z.1.2) := continuous_fst.snd
  have hw : Continuous (fun z : PathSpace => z.2) := continuous_snd
  exact ((body_closed c).preimage hx).inter (((body_closed e).preimage hy).inter
    (path_closed ha d p (fun z => z.2) (fun z => g z.1.1) (fun z => g z.1.2)
      (fun k => (continuous_apply k).comp hw) (hg.comp hx) (hg.comp hy)))

theorem hits_iff (ha : ClosedLayers A) (hg : Continuous g) (p : RouteWord) (c e : Cell) :
    (∃ x ∈ body c, ∃ y ∈ body e, (g x,g y) ∈ traceSet A p) ↔
      ∀ d, (window A g p c e d).Nonempty := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩ d
    obtain ⟨w,hw⟩ := (trace_iff_run (A := A) p (g x) (g y)).mp h
    exact ⟨((x,y),w),hx,hy,run_mono (agree_of_eq d) hw⟩
  · intro hn
    have hc := window_closed ha hg p c e
    have step : ∀ d, window A g p c e (d+1) ⊆ window A g p c e d := by
      intro d z hz
      have drop : ∀ x y, agree (d+1) x y → agree d x y := fun _ _ h => h.1
      exact ⟨hz.1,hz.2.1,run_mono drop hz.2.2⟩
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (window A g p c e) step hn (hc 0).isCompact hc
    have allD : ∀ d, z ∈ window A g p c e d := Set.mem_iInter.mp hz
    exact ⟨z.1.1,(allD 0).1,z.1.2,(allD 0).2.1,
      (trace_iff_run (A := A) p (g z.1.1) (g z.1.2)).mpr
        ⟨z.2,run_of_all (fun d => (allD d).2.2)⟩⟩

theorem seed_in_cell (hg : Continuous g) (d : ℕ) {c : Cell} {x : Vertex} (hx : x ∈ body c) :
    ∃ m, seedAt m ∈ body c ∧ trunc d (g x) = trunc d (g (seedAt m)) := by
  have ho := (agree_clopen d (g x)).isOpen.preimage hg
  have ha := (agree_clopen c.1 x).isOpen
  obtain ⟨m,hm⟩ := seed_hits_open (x := x) (ha.inter ho)
    ⟨agree_of_eq c.1 x x rfl,agree_of_eq d (g x) (g x) rfl⟩
  exact ⟨m,Eq.trans (show c.2 = trunc c.1 x from hx)
    ((agree_iff c.1 x (seedAt m)).mp hm.1),(agree_iff _ _ _).mp hm.2⟩

def sampleHit (tab : Tables ℕ) (tr : ℕ → Vertex) (p : RouteWord) (c e : Cell) (d : ℕ) : Prop :=
  ∃ m n, seedAt m ∈ body c ∧ seedAt n ∈ body e ∧
    route tab d p (trunc d (tr m)) (trunc d (tr n)) = true

theorem sample_iff (ht : Accurate A tab) (hg : Continuous g)
    (p : RouteWord) (c e : Cell) (d : ℕ) :
    sampleHit tab (g ∘ seedAt) p c e d ↔ (window A g p c e d).Nonempty := by
  constructor
  · rintro ⟨m,n,hm,hn,h⟩
    obtain ⟨w,hw⟩ := (route_iff ht d p (g (seedAt m)) (g (seedAt n))).mp h
    exact ⟨((seedAt m,seedAt n),w),hm,hn,hw⟩
  · rintro ⟨⟨⟨x,y⟩,w⟩,hx,hy,hw⟩
    obtain ⟨m,hm,em⟩ := seed_in_cell hg d (c := c) (x := x) hx
    obtain ⟨n,hn,en⟩ := seed_in_cell hg d (c := e) (x := y) hy
    have h := (route_iff ht d p (g x) (g y)).mpr ⟨w,hw⟩
    rw [em,en] at h
    exact ⟨m,n,hm,hn,h⟩

def misses (tab : Tables ℕ) (tr : ℕ → Vertex) (m : ℕ) (c e : Cell) : Prop :=
  ¬ ∀ d, sampleHit tab tr (wordAt m) c e d

theorem misses_iff (ha : ClosedLayers A) (ht : Accurate A tab) (hg : Continuous g)
    (m : ℕ) (c e : Cell) :
    misses tab (g ∘ seedAt) m c e ↔ Avoids (onCopy A g m) c e := by
  have he := (hits_iff ha hg (wordAt m) c e).trans
    (forall_congr' (fun d => (sample_iff ht hg (wordAt m) c e d).symm))
  constructor
  · intro hn x hx y hy hxy
    exact hn (he.mp ⟨x,hx,y,hy,hxy⟩)
  · intro hn hh
    obtain ⟨x,hx,y,hy,hxy⟩ := he.mpr hh
    exact hn x hx y hy hxy

def subTest (a b : Cell) : Prop :=
  ∀ k, seedAt k ∈ body a → seedAt k ∈ body b

theorem subTest_iff (a b : Cell) : subTest a b ↔ body a ⊆ body b := by
  constructor
  · intro ht x hx
    obtain ⟨k,hk,he⟩ := seed_in_cell continuous_id b.1 hx
    exact Eq.trans (show b.2 = trunc b.1 (seedAt k) from ht k hk) he.symm
  · exact fun h _ hm => h hm

def numericalNext (tab : Tables ℕ) (tr : ℕ → Vertex) {n : ℕ}
    (X : Boxes n) (Y : Boxes (n+1)) : Prop :=
  (∀ i, subTest (Y i) (children X i)) ∧
  ∀ t : Fusion.Task (n+1), t.1 ≠ t.2.1 → misses tab tr t.2.2.val (Y t.1) (Y t.2.1)

theorem numericalNext_eq (ha : ClosedLayers A) (ht : Accurate A tab) (hg : Continuous g)
    {n : ℕ} (X : Boxes n) :
    numericalNext tab (g ∘ seedAt) X = Next (onCopy A g) X := by
  funext Y
  apply propext
  constructor
  · rintro ⟨hr,htest⟩
    exact ⟨fun i => (subTest_iff _ _).mp (hr i),
      fun t h => (misses_iff ha ht hg _ _ _).mp (htest t h)⟩
  · rintro ⟨hr,htest⟩
    exact ⟨fun i => (subTest_iff _ _).mpr (hr i),
      fun t h => (misses_iff ha ht hg _ _ _).mpr (htest t h)⟩

def numericalFrames (tab : Tables ℕ) (tr : ℕ → Vertex) : (m : ℕ) → Boxes m
  | 0 => fun _ => stem 0 (fun _ => false)
  | m+1 => selectCode (children (numericalFrames tab tr m))
      (numericalNext tab tr (numericalFrames tab tr m))

theorem frames_eq (ha : ClosedLayers A) (ht : Accurate A tab) (hg : Continuous g) (m : ℕ) :
    numericalFrames tab (g ∘ seedAt) m = frames (onCopy A g) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [numericalFrames,frames,ih,numericalNext_eq ha ht hg]

/-- At bit k it suffices to pad the selected length-(k+1) box.
No truth predicate on an infinite collection of branches is needed. -/
def numericalBranch (tab : Tables ℕ) (tr : ℕ → Vertex) (x : Vertex) : Vertex :=
  fun k => pad (numericalFrames tab tr (k+1) (trunc (k+1) x)) false k

theorem numericalBranch_eq (ha : ClosedLayers A) (ht : Accurate A tab)
    (hg : Continuous g) (hi : Function.Injective g) (x : Vertex) :
    numericalBranch tab (g ∘ seedAt) x = branchMap (onCopy A g) x := by
  have hc := copy_closed ha hg
  have hf := copy_functional A hi
  funext k
  unfold numericalBranch
  rw [frames_eq ha ht hg]
  have hs := (frames_step hc hf k).1 (trunc (k+1) x)
  have hp := hs (pad_mem (frames (onCopy A g) (k+1) (trunc (k+1) x)) false)
  have hb := hs ((branch_spec hc hf).2 (k+1) x)
  exact (narrow_small (k+1) (frames (onCopy A g) k (trunc k x)) hp hb).2

/-- Recover a continuous map from the countable table on seed inputs. -/
def extendTrace (tr : ℕ → Vertex) (x : Vertex) : Vertex := by
  classical
  exact fun k => decide (∀ c : Cell, x ∈ body c →
    ∃ m, seedAt m ∈ body c ∧ tr m k = true)

theorem extendTrace_eq (hg : Continuous g) (x : Vertex) :
    extendTrace (g ∘ seedAt) x = g x := by
  classical
  funext k
  have he : extendTrace (g ∘ seedAt) x k = true ↔ g x k = true := by
    unfold extendTrace
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hc : IsClosed {y : Vertex | g y k = true} :=
        (isClopen_discrete {b : Bool | b = true}).isClosed.preimage
          ((continuous_apply k).comp hg)
      apply (closed_recovery hc x).mpr
      intro c hx
      obtain ⟨m,hm,hk⟩ := h c hx
      exact (mem_cylinderCode _ c).mpr ⟨seedAt m,hk,hm⟩
    · intro h c hx
      obtain ⟨m,hm,ht⟩ := seed_in_cell hg (k+1) hx
      exact ⟨m,hm,(congrFun ht ⟨k,Nat.lt_succ_self _⟩).symm.trans h⟩
  generalize extendTrace (g ∘ seedAt) x k = a at he ⊢
  generalize g x k = b at he ⊢
  cases a <;> cases b <;> simp_all

universe u
variable {ι : Type u} [LinearOrder ι]

abbrev LegTable := Bool → ℕ → Vertex

/-- Only records of earlier seed pairs are used to reconstruct the
finite tables. No search through a completed graph is involved. -/
def priorTables (L : InitialListings ι) (i : ι) (prior : (j : ι) → j < i → LegTable) :
    Tables ℕ := by
  classical
  exact fun n d =>
    match L.entry i n with
    | none => []
    | some j =>
      let t := prior j.val j.property
      (Finset.univ : Finset (Pair d)).toList.filter
        (fun w => decide (∃ m, record d (t false m,t true m) = w))

def legStep (L : InitialListings ι) (emb : ι → ℕ → Vertex)
    (i : ι) (prior : (j : ι) → j < i → LegTable) (b : Bool) (x : Vertex) : Vertex :=
  extendTrace (emb i) (numericalBranch (priorTables L i prior) (emb i)
    (CantorSplit.prepend b x))

def legRows (wf : WellFounded (fun i j : ι => i < j)) (L : InitialListings ι)
    (emb : ι → ℕ → Vertex) : ι → LegTable :=
  wf.fix (C := fun _ => LegTable) (fun i prior b m => legStep L emb i prior b (seedAt m))

variable (B : TreeBook ι)

def embedRows (i : ι) : ℕ → Vertex := B.embed i ∘ seedAt

def recordsAt : ι → LegTable := legRows B.wf B.enumeration (embedRows B)

theorem prior_accurate (i : ι) (prior : (j : ι) → j < i → LegTable)
    (ih : ∀ j hj b m, prior j hj b m = B.imageAt j b (seedAt m)) :
    Accurate (B.earlier i) (priorTables B.enumeration i prior) := by
  classical
  intro n d w
  unfold priorTables TreeBook.earlier TreeBook.past
  cases h : B.enumeration.entry i n with
  | none => simp [LayerCode.edge,emptyLayer]
  | some j =>
    simp only [List.mem_filter,Finset.mem_toList,Finset.mem_univ,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨m,hm⟩
      simp only [ih] at hm
      exact ⟨B.pairAt j.val (seedAt m),
        (B.edge_iff_pair _ _).mpr ⟨seedAt m,rfl⟩,hm⟩
    · rintro ⟨e,he,rfl⟩
      obtain ⟨m,hm⟩ := B.seed_record j.val d e he
      refine ⟨m,?_⟩
      simp only [ih]
      exact hm

theorem legStep_eq (i : ι) (prior : (j : ι) → j < i → LegTable)
    (ih : ∀ j hj b m, prior j hj b m = B.imageAt j b (seedAt m))
    (b : Bool) (x : Vertex) :
    legStep B.enumeration (embedRows B) i prior b x = B.imageAt i b x := by
  unfold legStep embedRows
  rw [extendTrace_eq (B.cont i),numericalBranch_eq (B.earlier_closed i)
    (prior_accurate B i prior ih) (B.cont i) (B.inj i)] <;> rfl

/-- The arithmetic recursion uses the book's predecessor listing and
the values of the original embeddings on a single countable sequence.
It returns the actual r7 matching, including its least-code choices. -/
theorem BX06 (i : ι) : ∀ b m, recordsAt B i b m = B.imageAt i b (seedAt m) := by
  refine B.wf.induction (C := fun j => ∀ b m,
    recordsAt B j b m = B.imageAt j b (seedAt m)) i ?_
  intro j ih b m
  unfold recordsAt legRows
  rw [WellFounded.fix_eq]
  exact legStep_eq B j (fun k _ => recordsAt B k) ih b (seedAt m)

theorem recover_leg (i : ι) (b : Bool) (z : Vertex) :
    let k := seedDigits (fun m => pairVertex (seedAt m) (recordsAt B i b m))
    decodedBits k false z = vertexCode (B.imageAt i b z) ∧
    decodedBits k true (B.imageAt i b z) = vertexCode z :=
  B.decode_from_trace i b _ (BX06 B i b) z

end
end RoyalCourtWOB.ProductModel.Matching
