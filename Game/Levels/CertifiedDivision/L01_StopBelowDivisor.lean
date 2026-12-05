import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 1
Title "余量小于除数时停机"
Introduction "王国的通信站正在验收一个自然数除法程序。它不断从剩余量 n 中扣除正除数 d，每扣一次就为商增加一。课程中的 `divide d hd n` 返回一个有序对，第一项是商，第二项是余数；hd 保证除数严格为正。\n\n先检查停止分支：当 n<d 时，已经不能再扣除一次完整的除数。"

Statement (n d : ℕ) (hd : 0<d) (h : n<d) : divide d hd n=(0,n) := by
  Hint "用 `rw [divide]` 展开一次程序方程，观察根据 n<d 作出的分支选择。"
  Hint (hidden := true) "`rw [divide, dite_eq_left h]` 使用已有的停止条件。"
  rw [divide, dite_eq_left h]

Conclusion "停止分支返回商 0 与原剩余量 n。这个基础情形决定递归在最终状态下会交付什么结果。"

/-- 反复扣减正除数，同时返回商和余数。 -/
DefinitionDoc OdysseyDivision.divide as "OdysseyDivision.divide" in "强归纳与商余算法"

/-- 依赖条件为真时选用左分支。 -/
TheoremDoc dite_eq_left as "dite_eq_left" in "强归纳与商余算法"
NewDefinition OdysseyDivision.divide
NewTheorem dite_eq_left
