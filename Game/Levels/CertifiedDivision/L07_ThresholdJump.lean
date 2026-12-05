import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 7
Title "在倍数边界跨越一步"
Introduction "工程师专门检查除法的分支边界：相邻输入 d−1 和 d。前者应当立即停止，后者恰好可以扣除一次，然后在零处停止。\n\n这关同时核验两组商余对。题面给出的 hd 保证 d>0，因此 d−1<d，且 0<d。"

Statement (d : ℕ) (hd : 0<d) : divide d hd (d-1)=(0,d-1) ∧ divide d hd d=(1,0) := by
  Hint "用 `constructor`。第一支展开 divide 并使用 `dite_eq_left (by omega)`。"
  Hint (hidden := true) "第二支先选递归分支 `dite_eq_right (by omega)`，用 `Nat.sub_self` 将子输入化为零，再展开 divide 并使用 hd 进入停止分支。"
  constructor
  · rw [divide, dite_eq_left (by omega)]
  · rw [divide, dite_eq_right (by omega), Nat.sub_self, divide, dite_eq_left hd]

Conclusion "在倍数边界跨过去的一步中，余数从 d−1 变为 0，商从 0 变为 1。这个例子能检查分支边界有没有差一错误，但不能代替全输入正确性证明。"

/-- 依赖条件为假时选用右分支。 -/
TheoremDoc dite_eq_right as "dite_eq_right" in "强归纳与商余算法"

/-- 自然数减去自身所得为零。 -/
TheoremDoc Nat.sub_self as "Nat.sub_self" in "强归纳与商余算法"
NewTheorem dite_eq_right Nat.sub_self
