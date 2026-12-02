import Lean

namespace OdysseyTest.Natural

/-- 后继就是再走一步 -/
theorem succ (n : Nat) : Nat.succ n = n + 1 := by
  exact Nat.succ_eq_add_one n

/-- 零次迭代 -/
theorem addZero (n : Nat) : n + 0 = n := by
  exact Nat.add_zero n

/-- 换一侧的零 -/
theorem zeroAdd (n : Nat) : 0 + n = n := by
  exact Nat.zero_add n

/-- 两步之后 -/
theorem addSucc (a b : Nat) : a + (b + 2) = (a + b) + 2 := by
  exact (Nat.add_assoc a b 2).symm

/-- 加法如何分组 -/
theorem assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  exact Nat.add_assoc a b c

/-- 从和式恢复原数 -/
theorem addCancel (a b k : Nat) (h : a + k = b + k) : a = b := by
  omega

/-- 两个相同的后继 -/
theorem doubleStep (n : Nat) : (n + 1) + (n + 1) = (n + n) + 2 := by
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- 倍数带来了见证 -/
theorem evenWitness (n : Nat) : ∃ k : Nat, n + n + 2 = k + k := by
  refine ⟨n + 1, ?_⟩
  omega

end OdysseyTest.Natural
