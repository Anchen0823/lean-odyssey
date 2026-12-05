import Game.Metadata
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

World "Algebra"
Level 5
Title "什么时候刚好相等"
Introduction "用双向证明刻画平方为零的条件。\n\n连续使用两条等价式时，从括号里面开始读。若 `f : A ↔ B`、`g : B ↔ C` 且 `u : A`，`g.mp (f.mp u)` 先得到 B，再得到 C。倒过来时要先找和当前目标匹配的那一侧。\n\n相关练习：[固定和时的下界](../algebra/4)。"

Statement (x y : ℝ) : (x - y) ^ 2 = 0 ↔ x = y := by
  Hint "从平方为零得到底数为零，再使用减法与等式的关系。输入 `constructor`。"
  Hint (hidden := true) "正向结合 sq_eq_zero_iff.mp 与 sub_eq_zero.mp。"
  constructor
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "这一步可用 `sq_eq_zero_iff`。平方为零恰好意味着底数为零。输入 `exact sub_eq_zero.mp ((sq_eq_zero_iff).mp {h})`。"
    exact sub_eq_zero.mp ((sq_eq_zero_iff).mp h)
  ·
    Hint (strict := true) "箭头或全称量词给出了可以先收下的条件。给新对象起名后，继续读右侧剩下的目标。输入 `intro h`。"
    intro h
    Hint (strict := true) "方括号里的等式依次改写目标。带 ← 的等式反向使用；观察目标中哪一项被替换。输入 `rw [{h}]`。"
    rw [h]
    Hint (strict := true) "把两边的多项式整理到同一种形式，比较对应的系数。输入 `ring`。"
    ring

Conclusion "等号条件给出唯一可能的相对位置。"

NewTheorem sq_eq_zero_iff sub_eq_zero
