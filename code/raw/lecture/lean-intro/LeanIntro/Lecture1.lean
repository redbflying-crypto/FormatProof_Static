/-
  Lecture 1 — Lean 4 as a functional programming language
  =========================================================
  Every code example from the Lecture 1 slides, in slide order.
  Comments of the form `-- ⇒ ...` show the output you should see in the
  VS Code infoview (put the cursor on the line).

  Everything except `MyNat` lives in `namespace L1`, so our names
  (`sum`, `Point`, `Tree`, ...) never clash with the standard library.
-/

namespace L1

/-! ## Slide: first contact — `#eval` and `#check` -/

#eval 2 + 3                    -- ⇒ 5
#eval "Hello, " ++ "Lean!"     -- ⇒ "Hello, Lean!"
#check 2 + 3                   -- ⇒ 2 + 3 : Nat
#check "hi"                    -- ⇒ "hi" : String

/-! ## Slide: basic types -/

#check (3 : Int)               -- ⇒ 3 : Int
#check true                    -- ⇒ Bool.true : Bool
#check 'a'                     -- ⇒ 'a' : Char
#check [1, 2, 3]               -- ⇒ [1, 2, 3] : List Nat
#check (3, true)               -- ⇒ (3, true) : Nat × Bool

#eval 7 / 2                    -- ⇒ 3     (natural-number division)
#eval 7 % 2                    -- ⇒ 1
#eval 2 - 5                    -- ⇒ 0     (Nat subtraction is truncated!)
#eval (2 - 5 : Int)            -- ⇒ -3

/-! ## Slide: defining functions -/

def double (n : Nat) : Nat := 2 * n

#eval double 21                -- ⇒ 42
#check double                  -- ⇒ L1.double (n : Nat) : Nat

def add3 (a b c : Nat) : Nat := a + b + c

#check add3 1                  -- ⇒ add3 1 : Nat → Nat → Nat   (currying)
#eval add3 1 2 3               -- ⇒ 6

-- Anonymous functions
#check fun (x : Nat) => x * x  -- ⇒ fun x => x * x : Nat → Nat
#eval (fun x => x * x) 7       -- ⇒ 49
#eval [1, 2, 3].map (· * 10)   -- ⇒ [10, 20, 30]

/-! ## Slide: types are values too -/

#check Nat                     -- ⇒ Nat : Type
#check Nat → Bool              -- ⇒ Nat → Bool : Type
#check Type                    -- ⇒ Type : Type 1
#check Prop                    -- ⇒ Prop : Type

/-! ## Slide: pattern matching -/

def isZero : Nat → Bool
  | 0     => true
  | _ + 1 => false

#eval isZero 0                 -- ⇒ true
#eval isZero 5                 -- ⇒ false

def describe (n : Nat) : String :=
  match n with
  | 0 => "zero"
  | 1 => "one"
  | _ => "many"

#eval describe 7               -- ⇒ "many"

/-! ## Slide: recursion -/

def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib n + fib (n + 1)

#eval (List.range 10).map fib  -- ⇒ [0, 1, 1, 2, 3, 5, 8, 13, 21, 34]

def sum : List Nat → Nat
  | []      => 0
  | x :: xs => x + sum xs

#eval sum [1, 2, 3, 4]         -- ⇒ 10

-- Lean rejects functions it cannot prove terminating.
-- Uncomment to see the error ("fail to show termination"):
-- def loop (n : Nat) : Nat := loop (n + 1)

/-! ## Slide: polymorphism — functions on `List α` -/

def myLength {α : Type} : List α → Nat
  | []      => 0
  | _ :: xs => 1 + myLength xs

def myReverse {α : Type} : List α → List α
  | []      => []
  | x :: xs => myReverse xs ++ [x]

def myMap {α β : Type} (f : α → β) : List α → List β
  | []      => []
  | x :: xs => f x :: myMap f xs

#eval myLength ["a", "b", "c"]     -- ⇒ 3
#eval myReverse [1, 2, 3]          -- ⇒ [3, 2, 1]
#eval myMap (· + 1) [1, 2, 3]      -- ⇒ [2, 3, 4]

/-! ## Slide: `Option` — functions that may fail -/

def safeHead {α : Type} : List α → Option α
  | []     => none
  | x :: _ => some x

#eval safeHead [1, 2, 3]           -- ⇒ some 1
#eval safeHead ([] : List Nat)     -- ⇒ none

/-! ## Slide: structures -/

structure Point where
  x : Nat
  y : Nat
  deriving Repr

def origin : Point := { x := 0, y := 0 }

def Point.add (p q : Point) : Point :=
  { x := p.x + q.x, y := p.y + q.y }

def p1 : Point := ⟨1, 2⟩             -- anonymous constructor

#eval p1.x                         -- ⇒ 1
#eval p1.add ⟨3, 4⟩                -- ⇒ { x := 4, y := 6 }

/-! ## Slide: inductive types — enumerations -/

inductive Weekday where
  | monday | tuesday | wednesday | thursday
  | friday | saturday | sunday
  deriving Repr

def Weekday.isWeekend : Weekday → Bool
  | .saturday | .sunday => true
  | _                   => false

#eval Weekday.saturday.isWeekend   -- ⇒ true
#eval Weekday.monday.isWeekend     -- ⇒ false

/-! ## Slide: recursive inductive types — binary trees -/

inductive Tree (α : Type) where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α
  deriving Repr

def Tree.size {α : Type} : Tree α → Nat
  | .leaf       => 0
  | .node l _ r => l.size + 1 + r.size

def Tree.mirror {α : Type} : Tree α → Tree α
  | .leaf       => .leaf
  | .node l x r => .node r.mirror x l.mirror

def t1 : Tree Nat :=
  .node (.node .leaf 1 .leaf) 2 (.node .leaf 3 .leaf)

#eval t1.size                      -- ⇒ 3

end L1

/-! ## Slide: build your own natural numbers
  (`MyNat` is at top level so Lecture 2 can extend `namespace MyNat`.) -/

inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat
  deriving Repr

namespace MyNat

def add : MyNat → MyNat → MyNat
  | n, zero   => n
  | n, succ m => succ (add n m)

instance : Add MyNat := ⟨add⟩      -- now we may write `a + b`

def toNat : MyNat → Nat
  | zero   => 0
  | succ n => toNat n + 1

def two : MyNat := succ (succ zero)

#eval (two + two).toNat            -- ⇒ 4

end MyNat
