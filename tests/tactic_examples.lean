-- Each named block is checked in the import environment of the student's level.

-- abel
example (a b : Int) : a + b = b + a := by abel

-- apply
example (p q : Prop) (h : p → q) (hp : p) : q := by apply h; exact hp

-- assumption
example (p : Prop) (h : p) : p := by assumption

-- by_cases
example (p : Prop) : p ∨ ¬ p := by by_cases h : p <;> simp [h]

-- by_contra
example (p : Prop) (h : ¬ ¬ p) : p := by by_contra hn; exact h hn

-- calc
example (a b c : Nat) (h : a = b) (k : b = c) : a = c := by
  calc a = b := h
       _ = c := k

-- cases
example (b : Bool) : (!(!b)) = b := by cases b <;> rfl

-- change
example (p : Prop) (hn : ¬ p) : p → False := by change ¬ p; exact hn

-- congr
example (a b : Nat) (h : a = b) : Nat.succ a = Nat.succ b := by congr 1

-- constructor
example (p : Prop) (h : p) : p ∧ p := by constructor <;> exact h

-- contradiction
example (p : Prop) (hp : p) (hn : ¬ p) : False := by contradiction

-- convert
example (a b : Nat) (p : Nat → Prop) (h : p a) (e : a = b) : p b := by
  convert h using 1
  exact e.symm

-- decide
example : (3 : Nat) < 5 := by decide

-- dsimp
example (p : Prop) (h : p) : (fun x => x) p := by dsimp; exact h

-- exact
example (p : Prop) (hp : p) : p := by exact hp

-- exact_mod_cast
example (a b : Nat) (h : a ≤ b) : (a : Int) ≤ (b : Int) := by exact_mod_cast h

-- exfalso
example (p : Prop) (h : False) : p := by exfalso; exact h

-- ext
example (f g : Nat → Nat) (h : ∀ n, f n = g n) : f = g := by ext n; exact h n

-- fin_cases
example (n : Nat) (h : n ∈ [2, 3]) : n = 2 ∨ n = 3 := by fin_cases h <;> simp

-- funext
example (f g : Nat → Nat) (h : ∀ n, f n = g n) : f = g := by funext n; exact h n

-- have
example (p : Prop) (h : p) : p := by have hp : p := h; exact hp

-- induction
example (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

-- interval_cases
example (n : Nat) (h : n ≤ 1) : n = 0 ∨ n = 1 := by interval_cases n <;> decide

-- intro
example (p : Prop) : p → p := by intro h; exact h

-- left
example (p q : Prop) (h : p) : p ∨ q := by left; exact h

-- let
example : ∃ n : Nat, n = 3 := by let n := 3; exact ⟨n, rfl⟩

-- linarith
example (a b : Int) (h : a ≤ b) : 2*a ≤ 2*b := by linarith

-- nlinarith
example (a : Int) : 0 ≤ a*a := by nlinarith [sq_nonneg a]

-- norm_num
example : (13 : Int) * 17 = 221 := by norm_num

-- obtain
example (p q : Prop) (h : p ∧ q) : p := by obtain ⟨hp, _⟩ := h; exact hp

-- omega
example (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega

-- positivity
example (n : Nat) : 0 < n + 1 := by positivity

-- rcases
example (p q : Prop) (h : p ∧ q) : p := by rcases h with ⟨hp, _⟩; exact hp

-- refine
example : ∃ n : Nat, n = 4 := by refine ⟨4, ?_⟩; rfl

-- rfl
example (n : Nat) : n = n := by rfl

-- right
example (p q : Prop) (h : q) : p ∨ q := by right; exact h

-- ring
example (a b : Int) : (a+b)^2 = a^2 + 2*a*b + b^2 := by ring

-- rintro
example (p q : Prop) : p ∧ q → p := by rintro ⟨hp, _⟩; exact hp

-- rw
example (p : Nat → Prop) (a b : Nat) (h : a = b) (hp : p b) : p a := by rw [h]; exact hp

-- simp
example (n : Nat) : n + 0 = n := by simp

-- simp_all
example (p q : Prop) (h : p) (e : p ↔ q) : q := by simp_all

-- simpa
example (p : Prop) (hp : p) : p ∧ True := by simpa using hp

-- specialize
example (p : Nat → Prop) (h : ∀ n, p n) : p 2 := by specialize h 2; exact h

-- split
example (b : Bool) : (if b then 1 else 2) ≤ 2 := by split <;> decide

-- subst
example (p : Nat → Prop) (a b : Nat) (h : a = b) (hp : p a) : p b := by subst b; exact hp

-- symm
example (a b : Nat) (h : a = b) : b = a := by symm; exact h

-- unfold
example (n : Nat) : _root_.id n = n := by unfold _root_.id; rfl

-- use
example (p : Nat → Prop) (x : Nat) (hx : ¬ p x) : ∃ y, ¬ p y := by use x
