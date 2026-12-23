import RHRed.GIGAGP.M149

/-!
Physical binary machine from Dirichlet_GRH_149.csv.

Each row gives the actions on 0 and 1, in that order. A right move is true.
A terminal configuration is absorbing, so the step function is total.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace GPArithmetic.M149.Machine

abbrev State := Fin 149

structure Action where
  write : Bool
  right : Bool
  target : Option State
  deriving DecidableEq, Repr

def table : Array (Action × Action) := #[
  (⟨true, false, some 1⟩, ⟨true, true, some 36⟩), -- 0
  (⟨false, false, some 2⟩, ⟨true, true, some 1⟩), -- 1
  (⟨true, false, some 3⟩, ⟨true, true, some 51⟩), -- 2
  (⟨false, false, some 4⟩, ⟨false, true, some 133⟩), -- 3
  (⟨true, false, some 5⟩, ⟨true, false, some 68⟩), -- 4
  (⟨true, false, some 6⟩, ⟨false, false, some 53⟩), -- 5
  (⟨false, false, some 7⟩, ⟨true, false, some 6⟩), -- 6
  (⟨true, false, some 8⟩, ⟨true, false, some 60⟩), -- 7
  (⟨false, false, some 9⟩, ⟨true, false, some 105⟩), -- 8
  (⟨true, false, some 10⟩, ⟨false, false, some 69⟩), -- 9
  (⟨false, false, some 11⟩, ⟨false, true, some 10⟩), -- 10
  (⟨true, false, some 12⟩, ⟨false, true, some 11⟩), -- 11
  (⟨false, false, some 13⟩, ⟨true, false, some 126⟩), -- 12
  (⟨true, false, some 14⟩, ⟨true, false, some 109⟩), -- 13
  (⟨true, false, some 15⟩, ⟨true, false, some 70⟩), -- 14
  (⟨false, false, some 16⟩, ⟨true, false, some 15⟩), -- 15
  (⟨true, false, some 17⟩, ⟨true, false, some 12⟩), -- 16
  (⟨true, false, some 18⟩, ⟨true, true, some 17⟩), -- 17
  (⟨true, false, some 19⟩, ⟨false, true, some 31⟩), -- 18
  (⟨true, false, some 20⟩, ⟨true, false, some 71⟩), -- 19
  (⟨true, false, some 21⟩, ⟨true, false, some 21⟩), -- 20
  (⟨false, true, some 27⟩, ⟨true, false, some 83⟩), -- 21
  (⟨true, true, some 79⟩, ⟨true, true, some 28⟩), -- 22
  (⟨false, true, some 22⟩, ⟨true, true, some 23⟩), -- 23
  (⟨false, true, some 23⟩, ⟨true, true, some 24⟩), -- 24
  (⟨false, true, some 24⟩, ⟨true, true, some 25⟩), -- 25
  (⟨false, true, some 25⟩, ⟨true, true, some 26⟩), -- 26
  (⟨false, true, some 26⟩, ⟨true, true, some 27⟩), -- 27
  (⟨true, true, some 17⟩, ⟨true, true, some 35⟩), -- 28
  (⟨true, false, some 30⟩, ⟨true, true, some 29⟩), -- 29
  (⟨false, false, some 33⟩, ⟨true, false, some 30⟩), -- 30
  (⟨false, true, some 29⟩, ⟨true, true, some 31⟩), -- 31
  (⟨false, true, some 0⟩, ⟨true, false, some 32⟩), -- 32
  (⟨false, false, some 32⟩, ⟨true, false, some 33⟩), -- 33
  (⟨true, false, some 33⟩, ⟨false, true, some 34⟩), -- 34
  (⟨false, false, some 34⟩, ⟨true, true, some 35⟩), -- 35
  (⟨false, false, some 37⟩, ⟨true, false, some 41⟩), -- 36
  (⟨false, false, some 38⟩, ⟨true, false, some 37⟩), -- 37
  (⟨false, true, some 39⟩, ⟨true, false, some 37⟩), -- 38
  (⟨false, true, some 40⟩, ⟨true, false, some 137⟩), -- 39
  (⟨false, true, some 139⟩, ⟨true, true, some 44⟩), -- 40
  (⟨true, true, some 42⟩, ⟨false, false, some 41⟩), -- 41
  (⟨false, true, some 43⟩, ⟨true, true, some 110⟩), -- 42
  (⟨false, true, some 31⟩, ⟨true, true, some 43⟩), -- 43
  (⟨false, true, some 1⟩, ⟨true, true, some 46⟩), -- 44
  (⟨true, true, some 47⟩, ⟨false, true, some 45⟩), -- 45
  (⟨false, false, some 45⟩, ⟨true, true, some 46⟩), -- 46
  (⟨false, false, some 48⟩, ⟨true, true, some 46⟩), -- 47
  (⟨false, false, some 50⟩, ⟨false, false, some 48⟩), -- 48
  (⟨false, false, some 49⟩, ⟨false, false, some 86⟩), -- 49
  (⟨false, false, some 49⟩, ⟨true, false, some 50⟩), -- 50
  (⟨true, false, some 52⟩, ⟨true, true, some 85⟩), -- 51
  (⟨true, true, some 5⟩, ⟨true, false, some 52⟩), -- 52
  (⟨false, false, some 54⟩, ⟨true, false, some 53⟩), -- 53
  (⟨true, true, some 55⟩, ⟨true, false, some 113⟩), -- 54
  (⟨false, true, some 59⟩, ⟨false, true, some 91⟩), -- 55
  (⟨false, false, some 7⟩, ⟨true, true, some 56⟩), -- 56
  (⟨false, true, some 56⟩, ⟨true, true, some 57⟩), -- 57
  (⟨false, true, some 57⟩, ⟨true, true, some 58⟩), -- 58
  (⟨false, true, some 58⟩, ⟨true, true, some 59⟩), -- 59
  (⟨false, true, some 61⟩, ⟨true, true, some 64⟩), -- 60
  (⟨false, true, some 62⟩, ⟨true, true, some 61⟩), -- 61
  (⟨false, false, some 63⟩, ⟨true, true, some 61⟩), -- 62
  (⟨false, false, some 8⟩, ⟨true, true, some 117⟩), -- 63
  (⟨true, true, some 67⟩, ⟨false, true, some 64⟩), -- 64
  (⟨true, false, some 108⟩, ⟨true, true, some 65⟩), -- 65
  (⟨false, true, some 65⟩, ⟨true, true, some 66⟩), -- 66
  (⟨false, true, some 66⟩, ⟨true, true, some 67⟩), -- 67
  (⟨false, false, some 99⟩, ⟨true, false, some 130⟩), -- 68
  (⟨false, false, some 104⟩, ⟨false, false, some 69⟩), -- 69
  (⟨false, false, some 13⟩, ⟨true, false, some 72⟩), -- 70
  (⟨false, true, some 26⟩, ⟨true, false, some 73⟩), -- 71
  (⟨false, false, some 19⟩, ⟨true, false, some 72⟩), -- 72
  (⟨false, false, some 74⟩, ⟨true, false, some 73⟩), -- 73
  (⟨false, true, some 75⟩, ⟨true, false, some 73⟩), -- 74
  (⟨false, true, some 78⟩, ⟨false, false, some 77⟩), -- 75
  (⟨false, false, some 14⟩, ⟨true, false, some 76⟩), -- 76
  (⟨false, false, some 76⟩, ⟨true, false, some 77⟩), -- 77
  (⟨false, true, some 42⟩, ⟨true, true, some 78⟩), -- 78
  (⟨true, true, some 80⟩, ⟨true, true, some 119⟩), -- 79
  (⟨true, true, some 81⟩, ⟨true, true, some 80⟩), -- 80
  (⟨false, true, some 82⟩, ⟨false, true, some 82⟩), -- 81
  (⟨true, false, some 83⟩, ⟨true, false, some 83⟩), -- 82
  (⟨false, false, some 84⟩, ⟨false, false, some 106⟩), -- 83
  (⟨false, true, some 51⟩, ⟨true, false, some 84⟩), -- 84
  (⟨false, true, some 89⟩, ⟨false, false, some 50⟩), -- 85
  (⟨false, true, some 90⟩, ⟨true, true, some 87⟩), -- 86
  (⟨false, true, some 87⟩, ⟨true, true, some 88⟩), -- 87
  (⟨true, true, some 85⟩, ⟨true, true, some 88⟩), -- 88
  (⟨false, false, some 48⟩, ⟨true, true, some 20⟩), -- 89
  (⟨true, true, some 90⟩, ⟨true, false, some 55⟩), -- 90
  (⟨true, true, some 92⟩, ⟨true, true, some 91⟩), -- 91
  (⟨true, true, some 93⟩, ⟨true, true, some 80⟩), -- 92
  (⟨false, false, some 75⟩, ⟨true, true, some 94⟩), -- 93
  (⟨false, false, some 95⟩, ⟨false, false, some 69⟩), -- 94
  (⟨false, true, some 96⟩, ⟨false, false, some 95⟩), -- 95
  (⟨true, false, some 68⟩, ⟨true, false, some 115⟩), -- 96
  (⟨false, false, some 53⟩, ⟨true, false, some 97⟩), -- 97
  (⟨false, false, some 97⟩, ⟨true, false, some 98⟩), -- 98
  (⟨false, false, some 98⟩, ⟨true, false, some 99⟩), -- 99
  (⟨false, true, some 79⟩, ⟨true, false, some 100⟩), -- 100
  (⟨false, false, some 100⟩, ⟨true, false, some 101⟩), -- 101
  (⟨false, false, some 101⟩, ⟨true, false, some 102⟩), -- 102
  (⟨false, false, some 102⟩, ⟨true, false, some 103⟩), -- 103
  (⟨false, false, some 103⟩, ⟨true, false, some 104⟩), -- 104
  (⟨false, false, some 103⟩, ⟨true, true, some 83⟩), -- 105
  (⟨false, false, some 15⟩, ⟨true, false, some 106⟩), -- 106
  (⟨false, false, some 6⟩, ⟨true, false, some 107⟩), -- 107
  (⟨false, false, some 107⟩, ⟨true, false, some 108⟩), -- 108
  (⟨false, true, some 61⟩, ⟨true, true, some 11⟩), -- 109
  (⟨false, true, some 111⟩, ⟨true, true, some 46⟩), -- 110
  (⟨false, true, some 112⟩, ⟨true, true, some 111⟩), -- 111
  (⟨false, false, some 3⟩, ⟨true, true, some 111⟩), -- 112
  (⟨false, true, some 116⟩, ⟨true, true, some 118⟩), -- 113
  (⟨false, false, some 96⟩, ⟨true, true, some 114⟩), -- 114
  (⟨true, true, some 114⟩, ⟨false, true, some 117⟩), -- 115
  (⟨false, false, some 73⟩, ⟨true, true, some 115⟩), -- 116
  (⟨false, true, some 63⟩, ⟨true, true, some 117⟩), -- 117
  (⟨true, false, some 116⟩, ⟨false, true, some 118⟩), -- 118
  (⟨false, true, some 124⟩, ⟨true, true, some 46⟩), -- 119
  (⟨false, false, some 121⟩, ⟨true, true, some 120⟩), -- 120
  (⟨false, true, some 135⟩, ⟨false, false, some 121⟩), -- 121
  (⟨false, true, some 120⟩, ⟨true, true, some 122⟩), -- 122
  (⟨false, true, some 122⟩, ⟨true, true, some 123⟩), -- 123
  (⟨false, true, some 123⟩, ⟨true, true, some 124⟩), -- 124
  (⟨true, false, some 128⟩, ⟨false, false, some 125⟩), -- 125
  (⟨false, true, some 125⟩, ⟨true, false, some 126⟩), -- 126
  (⟨true, true, some 140⟩, ⟨true, true, some 127⟩), -- 127
  (⟨false, false, some 127⟩, ⟨true, false, some 128⟩), -- 128
  (⟨true, false, some 131⟩, ⟨false, false, some 129⟩), -- 129
  (⟨false, true, some 129⟩, ⟨true, false, some 130⟩), -- 130
  (⟨false, true, some 132⟩, ⟨true, false, some 130⟩), -- 131
  (⟨false, true, some 134⟩, ⟨false, true, some 132⟩), -- 132
  (⟨true, true, some 3⟩, ⟨true, true, some 133⟩), -- 133
  (⟨false, true, some 133⟩, ⟨true, true, some 134⟩), -- 134
  (⟨true, false, some 136⟩, ⟨true, true, some 141⟩), -- 135
  (⟨false, false, some 137⟩, ⟨false, true, some 146⟩), -- 136
  (⟨false, false, some 39⟩, ⟨true, false, some 137⟩), -- 137
  (⟨false, true, some 135⟩, ⟨true, true, some 138⟩), -- 138
  (⟨false, true, some 138⟩, ⟨true, true, some 139⟩), -- 139
  (⟨false, false, some 106⟩, ⟨false, true, some 127⟩), -- 140
  (⟨false, true, some 148⟩, ⟨true, false, some 144⟩), -- 141
  (⟨false, false, some 142⟩, ⟨false, false, some 143⟩), -- 142
  (⟨false, false, some 136⟩, ⟨true, true, some 144⟩), -- 143
  (⟨false, true, some 144⟩, ⟨false, true, some 145⟩), -- 144
  (⟨false, true, none⟩, ⟨true, false, some 142⟩), -- 145
  (⟨false, true, some 146⟩, ⟨false, true, some 10⟩), -- 146
  (⟨false, true, some 0⟩, ⟨true, true, some 147⟩), -- 147
  (⟨false, true, some 147⟩, ⟨true, true, some 148⟩) -- 148
]

theorem table_size : table.size = 149 := by rfl

def transition (s : State) (bit : Bool) : Action :=
  let row := table[s.val]'(by rw [table_size]; exact s.isLt)
  if bit then row.2 else row.1

theorem unique_halt :
    ∀ (s : State) (b : Bool),
      (transition s b).target = none ↔ s = 145 ∧ b = false := by
  decide +kernel

theorem halt_action : transition 145 false = ⟨false, true, none⟩ := by rfl

/-- Both lists are nearest-cell first. The scanned bit heads right.
Cells outside these finite windows are zero on either side. -/
structure Config where
  state : Option State
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def atState (s : State) (l r : List Bool) : Config := ⟨some s, l, r⟩
def blank : Config := atState 0 [] []

def step (c : Config) : Config :=
  match c.state with
  | none => c
  | some s =>
    let a := transition s (c.right.headD false)
    if a.right then
      ⟨a.target, a.write :: c.left, c.right.tail⟩
    else
      ⟨a.target, c.left.tail, c.left.headD false :: a.write :: c.right.tail⟩

def run : ℕ → Config → Config
  | 0, c => c
  | t + 1, c => run t (step c)

def Halts (c : Config) : Prop := ∃ t, (run t c).state = none
def HaltsOnBlank : Prop := Halts blank

theorem halts_step (c : Config) : Halts c ↔ Halts (step c) := by
  constructor
  · rintro ⟨_ | n, h⟩
    · change c.state = none at h
      exact ⟨0, by change (step c).state = none; simp [step, h]⟩
    · exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, h⟩

theorem halts_run (t : ℕ) (c : Config) : Halts c ↔ Halts (run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact (halts_step c).trans (ih (step c))

/-- The zipper's left list is reversed. The initial runs to the left of n
encode r = 4, x = 1, y = a = h = 0. -/
def nextLeft : List Bool := [false, true, false, true, false, true, false, true, true, false, true, true, true, true, true, false]

def printed : Config := atState 22 nextLeft [true, true, false, true, false, true]
def firstPair : Config := atState 0 nextLeft [true, false, true, true, false, true]

/-- Printer and traversal to next, then the first pair q = 2, n = 0. -/
theorem printer : run 37 blank = printed := by rfl
theorem first_advance : run 8 printed = firstPair := by rfl

theorem haltsOnBlank_iff_firstPair : HaltsOnBlank ↔ Halts firstPair := by
  unfold HaltsOnBlank
  rw [halts_run 37 blank, printer, halts_run 8 printed, first_advance]

#print axioms unique_halt
#print axioms haltsOnBlank_iff_firstPair

end GPArithmetic.M149.Machine
