import Std
namespace M149
set_option autoImplicit false
abbrev Tape := Nat → Bool
def Z : Tape := fun _ => false
def P (b : Bool) (x : Tape) : Tape
  | 0 => b
  | n+1 => x n
def S (b : Bool) : Nat → Tape → Tape
  | 0, x => x
  | n+1, x => P b (S b n x)
theorem pz : P false Z = Z := by funext i; cases i <;> rfl
theorem sz (n : Nat) : S false n Z = Z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih, pz]
theorem sp (b : Bool) (n : Nat) (x : Tape) :
    S b n (P b x) = P b (S b n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [S, ih]
theorem ss (b : Bool) (n m : Nat) (x : Tape) :
    S b (n+m) x = S b m (S b n x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, S, ih, S]
structure C where
  q : Nat
  l : Tape
  r : Tape
def R (q : Nat) (l r : Tape) : C := ⟨q,l,r⟩
def L (q : Nat) (l r : Tape) : C := ⟨q,fun i => l (i+1),P (l 0) r⟩
theorem lp (q : Nat) (b : Bool) (l r : Tape) :
    L q (P b l) r = R q l (P b r) := rfl
abbrev Act := Bool × Bool × Nat -- write, move right, next (149 halts)

def δ (q : Nat) (b : Bool) : Act :=
  match q with
  | 0 => if b then (true, true, 36) else (true, false, 1)
  | 1 => if b then (true, true, 1) else (false, false, 2)
  | 2 => if b then (true, true, 51) else (true, false, 3)
  | 3 => if b then (false, true, 133) else (false, false, 4)
  | 4 => if b then (true, false, 68) else (true, false, 5)
  | 5 => if b then (false, false, 53) else (true, false, 6)
  | 6 => if b then (true, false, 6) else (false, false, 7)
  | 7 => if b then (true, false, 60) else (true, false, 8)
  | 8 => if b then (true, false, 105) else (false, false, 9)
  | 9 => if b then (false, false, 69) else (true, false, 10)
  | 10 => if b then (false, true, 10) else (false, false, 11)
  | 11 => if b then (false, true, 11) else (true, false, 12)
  | 12 => if b then (true, false, 126) else (false, false, 13)
  | 13 => if b then (true, false, 109) else (true, false, 14)
  | 14 => if b then (true, false, 70) else (true, false, 15)
  | 15 => if b then (true, false, 15) else (false, false, 16)
  | 16 => if b then (true, false, 12) else (true, false, 17)
  | 17 => if b then (true, true, 17) else (true, false, 18)
  | 18 => if b then (false, true, 31) else (true, false, 19)
  | 19 => if b then (true, false, 71) else (true, false, 20)
  | 20 => if b then (true, false, 21) else (true, false, 21)
  | 21 => if b then (true, false, 83) else (false, true, 27)
  | 22 => if b then (true, true, 28) else (true, true, 79)
  | 23 => if b then (true, true, 23) else (false, true, 22)
  | 24 => if b then (true, true, 24) else (false, true, 23)
  | 25 => if b then (true, true, 25) else (false, true, 24)
  | 26 => if b then (true, true, 26) else (false, true, 25)
  | 27 => if b then (true, true, 27) else (false, true, 26)
  | 28 => if b then (true, true, 35) else (true, true, 17)
  | 29 => if b then (true, true, 29) else (true, false, 30)
  | 30 => if b then (true, false, 30) else (false, false, 33)
  | 31 => if b then (true, true, 31) else (false, true, 29)
  | 32 => if b then (true, false, 32) else (false, true, 0)
  | 33 => if b then (true, false, 33) else (false, false, 32)
  | 34 => if b then (false, true, 34) else (true, false, 33)
  | 35 => if b then (true, true, 35) else (false, false, 34)
  | 36 => if b then (true, false, 41) else (false, false, 37)
  | 37 => if b then (true, false, 37) else (false, false, 38)
  | 38 => if b then (true, false, 37) else (false, true, 39)
  | 39 => if b then (true, false, 137) else (false, true, 40)
  | 40 => if b then (true, true, 44) else (false, true, 139)
  | 41 => if b then (false, false, 41) else (true, true, 42)
  | 42 => if b then (true, true, 110) else (false, true, 43)
  | 43 => if b then (true, true, 43) else (false, true, 31)
  | 44 => if b then (true, true, 46) else (false, true, 1)
  | 45 => if b then (false, true, 45) else (true, true, 47)
  | 46 => if b then (true, true, 46) else (false, false, 45)
  | 47 => if b then (true, true, 46) else (false, false, 48)
  | 48 => if b then (false, false, 48) else (false, false, 50)
  | 49 => if b then (false, false, 86) else (false, false, 49)
  | 50 => if b then (true, false, 50) else (false, false, 49)
  | 51 => if b then (true, true, 85) else (true, false, 52)
  | 52 => if b then (true, false, 52) else (true, true, 5)
  | 53 => if b then (true, false, 53) else (false, false, 54)
  | 54 => if b then (true, false, 113) else (true, true, 55)
  | 55 => if b then (false, true, 91) else (false, true, 59)
  | 56 => if b then (true, true, 56) else (false, false, 7)
  | 57 => if b then (true, true, 57) else (false, true, 56)
  | 58 => if b then (true, true, 58) else (false, true, 57)
  | 59 => if b then (true, true, 59) else (false, true, 58)
  | 60 => if b then (true, true, 64) else (false, true, 61)
  | 61 => if b then (true, true, 61) else (false, true, 62)
  | 62 => if b then (true, true, 61) else (false, false, 63)
  | 63 => if b then (true, true, 117) else (false, false, 8)
  | 64 => if b then (false, true, 64) else (true, true, 67)
  | 65 => if b then (true, true, 65) else (true, false, 108)
  | 66 => if b then (true, true, 66) else (false, true, 65)
  | 67 => if b then (true, true, 67) else (false, true, 66)
  | 68 => if b then (true, false, 130) else (false, false, 99)
  | 69 => if b then (false, false, 69) else (false, false, 104)
  | 70 => if b then (true, false, 72) else (false, false, 13)
  | 71 => if b then (true, false, 73) else (false, true, 26)
  | 72 => if b then (true, false, 72) else (false, false, 19)
  | 73 => if b then (true, false, 73) else (false, false, 74)
  | 74 => if b then (true, false, 73) else (false, true, 75)
  | 75 => if b then (false, false, 77) else (false, true, 78)
  | 76 => if b then (true, false, 76) else (false, false, 14)
  | 77 => if b then (true, false, 77) else (false, false, 76)
  | 78 => if b then (true, true, 78) else (false, true, 42)
  | 79 => if b then (true, true, 119) else (true, true, 80)
  | 80 => if b then (true, true, 80) else (true, true, 81)
  | 81 => if b then (false, true, 82) else (false, true, 82)
  | 82 => if b then (true, false, 83) else (true, false, 83)
  | 83 => if b then (false, false, 106) else (false, false, 84)
  | 84 => if b then (true, false, 84) else (false, true, 51)
  | 85 => if b then (false, false, 50) else (false, true, 89)
  | 86 => if b then (true, true, 87) else (false, true, 90)
  | 87 => if b then (true, true, 88) else (false, true, 87)
  | 88 => if b then (true, true, 88) else (true, true, 85)
  | 89 => if b then (true, true, 20) else (false, false, 48)
  | 90 => if b then (true, false, 55) else (true, true, 90)
  | 91 => if b then (true, true, 91) else (true, true, 92)
  | 92 => if b then (true, true, 80) else (true, true, 93)
  | 93 => if b then (true, true, 94) else (false, false, 75)
  | 94 => if b then (false, false, 69) else (false, false, 95)
  | 95 => if b then (false, false, 95) else (false, true, 96)
  | 96 => if b then (true, false, 115) else (true, false, 68)
  | 97 => if b then (true, false, 97) else (false, false, 53)
  | 98 => if b then (true, false, 98) else (false, false, 97)
  | 99 => if b then (true, false, 99) else (false, false, 98)
  | 100 => if b then (true, false, 100) else (false, true, 79)
  | 101 => if b then (true, false, 101) else (false, false, 100)
  | 102 => if b then (true, false, 102) else (false, false, 101)
  | 103 => if b then (true, false, 103) else (false, false, 102)
  | 104 => if b then (true, false, 104) else (false, false, 103)
  | 105 => if b then (true, true, 83) else (false, false, 103)
  | 106 => if b then (true, false, 106) else (false, false, 15)
  | 107 => if b then (true, false, 107) else (false, false, 6)
  | 108 => if b then (true, false, 108) else (false, false, 107)
  | 109 => if b then (true, true, 11) else (false, true, 61)
  | 110 => if b then (true, true, 46) else (false, true, 111)
  | 111 => if b then (true, true, 111) else (false, true, 112)
  | 112 => if b then (true, true, 111) else (false, false, 3)
  | 113 => if b then (true, true, 118) else (false, true, 116)
  | 114 => if b then (true, true, 114) else (false, false, 96)
  | 115 => if b then (false, true, 117) else (true, true, 114)
  | 116 => if b then (true, true, 115) else (false, false, 73)
  | 117 => if b then (true, true, 117) else (false, true, 63)
  | 118 => if b then (false, true, 118) else (true, false, 116)
  | 119 => if b then (true, true, 46) else (false, true, 124)
  | 120 => if b then (true, true, 120) else (false, false, 121)
  | 121 => if b then (false, false, 121) else (false, true, 135)
  | 122 => if b then (true, true, 122) else (false, true, 120)
  | 123 => if b then (true, true, 123) else (false, true, 122)
  | 124 => if b then (true, true, 124) else (false, true, 123)
  | 125 => if b then (false, false, 125) else (true, false, 128)
  | 126 => if b then (true, false, 126) else (false, true, 125)
  | 127 => if b then (true, true, 127) else (true, true, 140)
  | 128 => if b then (true, false, 128) else (false, false, 127)
  | 129 => if b then (false, false, 129) else (true, false, 131)
  | 130 => if b then (true, false, 130) else (false, true, 129)
  | 131 => if b then (true, false, 130) else (false, true, 132)
  | 132 => if b then (false, true, 132) else (false, true, 134)
  | 133 => if b then (true, true, 133) else (true, true, 3)
  | 134 => if b then (true, true, 134) else (false, true, 133)
  | 135 => if b then (true, true, 141) else (true, false, 136)
  | 136 => if b then (false, true, 146) else (false, false, 137)
  | 137 => if b then (true, false, 137) else (false, false, 39)
  | 138 => if b then (true, true, 138) else (false, true, 135)
  | 139 => if b then (true, true, 139) else (false, true, 138)
  | 140 => if b then (false, true, 127) else (false, false, 106)
  | 141 => if b then (true, false, 144) else (false, true, 148)
  | 142 => if b then (false, false, 143) else (false, false, 142)
  | 143 => if b then (true, true, 144) else (false, false, 136)
  | 144 => if b then (false, true, 145) else (false, true, 144)
  | 145 => if b then (true, false, 142) else (false, true, 149)
  | 146 => if b then (false, true, 10) else (false, true, 146)
  | 147 => if b then (true, true, 147) else (false, true, 0)
  | 148 => if b then (true, true, 148) else (false, true, 147)
  | _ => (b, true, 149)
def step (c : C) : C :=
  if c.q = 149 then c else
  let a := δ c.q (c.r 0)
  let t := fun i => c.r (i+1)
  if a.2.1 then R a.2.2 (P a.1 c.l) t else L a.2.2 c.l (P a.1 t)

def run : Nat → C → C
  | 0, c => c
  | n+1, c => run n (step c)
def blank : C := R 0 Z Z
def Halts (x : C) := ∃ k, (run k x).q = 149
def Nonhalting := ¬Halts blank
def To (x y : C) := ∃ k, run k x = y
infix:40 " ⟶* " => To
theorem run_add (m n : Nat) (c : C) : run (m+n) c = run n (run m c) := by
  induction m generalizing c with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add, run, ih]; rfl
theorem To.refl (x : C) : x ⟶* x := ⟨0,rfl⟩
theorem To.trans {x y z : C} (h : x ⟶* y) (g : y ⟶* z) : x ⟶* z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨a+b,run_add _ _ _⟩
theorem To.back {x y : C} (h : x ⟶* y) (g : Halts y) : Halts x := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b, by rw [run_add,hb]⟩
theorem one {x y : C} (h : step x = y) : x ⟶* y := ⟨1,h⟩
theorem pushR {q : Nat} {b w : Bool}
    (h : ∀ l r, R q l (P b r) ⟶* R q (P w l) r) (n : Nat) (l r : Tape) :
    R q l (S b n r) ⟶* R q (S w n l) r := by
  induction n generalizing l with
  | zero => exact To.refl _
  | succ n ih =>
    rw [S,S,← sp w n]
    exact (h _ _).trans (ih _)
theorem pushL {q : Nat} {b w : Bool}
    (h : ∀ l r, L q (P b l) r ⟶* L q l (P w r)) (n : Nat) (l r : Tape) :
    L q (S b n l) r ⟶* L q l (S w n r) := by
  induction n generalizing r with
  | zero => exact To.refl _
  | succ n ih =>
    rw [S,S,← sp w n]
    exact (h _ _).trans (ih _)
variable {q n : Nat} {l r : Tape} {b : Bool} {c : C}
theorem blankR (h : R q l (P false Z) ⟶* c) : R q l Z ⟶* c := by rwa [pz] at h
theorem blankL (h : L q (P false Z) r ⟶* c) : L q Z r ⟶* c := by rwa [pz] at h
theorem swapR (h : R q l (P b (S b n r)) ⟶* c) : R q l (S b n (P b r)) ⟶* c := by rwa [sp]
theorem swapL (h : L q (P b (S b n l)) r ⟶* c) : L q (S b n (P b l)) r ⟶* c := by rwa [sp]
end M149
