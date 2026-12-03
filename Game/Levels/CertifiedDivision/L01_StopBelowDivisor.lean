import Game.Metadata
import OdysseyDivision
import Mathlib.Tactic.Ring

open OdysseyDivision

World "CertifiedDivision"
Level 1
Title "余量小于除数时停机"
Introduction "判断输入已经小于除数时程序返回的商和余数。\n\n相关练习：[拼接两个低位优先字段](../binarycoding/7)。"

Statement (n d : ℕ) (hd : 0<d) (h : n<d) : divide d hd n=(0,n) := by
  Hint "展开一次程序方程。输入 `rw [divide, dite_eq_left h]`。"
  Hint (hidden := true) "小于除数正好是停止分支的条件。"
  rw [divide, dite_eq_left h]

Conclusion "每个停止状态都有明确的返回值。"

/-- 反复扣减正除数，同时返回商和余数。 -/
DefinitionDoc OdysseyDivision.divide as "OdysseyDivision.divide" in "自然数与整除"

/-- 依赖条件为真时选用左分支。 -/
TheoremDoc dite_eq_left as "dite_eq_left" in "商余与归纳"
NewDefinition OdysseyDivision.divide
NewTheorem dite_eq_left
