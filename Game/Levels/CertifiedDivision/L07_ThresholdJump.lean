import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 7
Title "在倍数边界跨越一步"
Introduction "证明正除数的相邻两次输入 d−1、d 的程序输出，从最大可能余数跳到商一余零。\n\n相关练习：[从规范分解读出商](../certifieddivision/6)。"

Statement (d : ℕ) (hd : 0<d) : divide d hd (d-1)=(0,d-1) ∧ divide d hd d=(1,0) := by
  Hint "分别判断两个相邻输入是否到达除数。输入 `constructor`。"
  Hint (hidden := true) "第二个输入仅扣除一次就到零。"
  constructor
  ·
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [divide, dite_eq_left (by omega)]`。"
    rw [divide, dite_eq_left (by omega)]
  ·
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [divide, dite_eq_right (by omega), Nat.sub_self, divide, dite_eq_left hd]`。"
    rw [divide, dite_eq_right (by omega), Nat.sub_self, divide, dite_eq_left hd]

Conclusion "边界例子同时验证商跳变和余数归零。"

/-- 依赖条件为假时选用右分支。 -/
TheoremDoc dite_eq_right as "dite_eq_right" in "商余与归纳"

/-- 自然数减去自身所得为零。 -/
TheoremDoc Nat.sub_self as "Nat.sub_self" in "商余与归纳"
NewTheorem dite_eq_right Nat.sub_self
