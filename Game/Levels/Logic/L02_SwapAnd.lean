import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 2
Title "交换两个条件"
Introduction "从一对同时成立的条件构造顺序相反的一对。\n\n`P ∧ Q` 读作“P 和 Q 都成立”。若手里有 `u : P ∧ Q`，`u.1` 就是 P 的证明，`u.2` 就是 Q 的证明。若要建立一对证明，单独输入 `constructor`，依次完成左、右两个目标。 [写法速查](/odyssey-review/syntax.html#pairs)\n\n相关练习：[把假设交还给目标](../logic/1)。"

Statement (P Q : Prop) : P ∧ Q → Q ∧ P := by
  Hint "先给前提起名，然后用 constructor 将结论分成两项。输入 `intro h`。"
  Hint (hidden := true) "若 h : P ∧ Q，第一个新目标 Q 对应 h.2。"
  intro h
  Hint "手里的 {h} 有两项证据，目标也要求两项。输入 `constructor`，先看第一项目标是什么。"
  constructor
  · Hint "现在需要 Q。在 {h} 的类型 P ∧ Q 里，Q 排第二，所以 `{h}.2` 正好是它的证明。"
    Hint (strict := true) (hidden := true) "输入 `exact {h}.2`。"
    exact h.2
  · Hint "现在需要 P。看 {h} 中的第一项，用 `exact` 把它交给目标。"
    Hint (strict := true) (hidden := true) "输入 `exact {h}.1`。"
    exact h.1

Conclusion "投影 .1 和 .2 读取合取左、右两项；目标决定取用顺序。"

NewTactic constructor
