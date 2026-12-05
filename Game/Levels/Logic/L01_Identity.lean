import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 1
Title "把假设交还给目标"
Introduction "港口的引路人林舟把一张通行证递给你。只要能出示它，便可进入森林。\n\n用 P 表示持有通行证这一命题。目标 `P → P` 读作「如果 P 成立，那么 P 成立」。先把箭头左侧的条件引入上下文，再从上下文里找一份证明交给 Lean。每次输入一条策略，执行后看看目标有什么变化。"

Statement (P : Prop) : P → P := by
  Hint "先看目标最外层的箭头。左边是可以假设的条件，右边是必须证明的结论。"
  Hint (hidden := true) "依次输入 `intro h` 和 `exact h`。这里的 h 是你给假设取的名字。"
  intro hp
  Hint "现在目标是 P，手中的 {hp} 也具有类型 P。把这份证明直接交给 Lean。"
  exact hp

Conclusion "通行证核验成功。`intro` 让你获得假设，`exact` 用已有的证明结束目标。下一关，登记员会同时要求两份证据。"

/-- 在已有假设中寻找一个类型正好等于当前目标的证明。 -/
TacticDoc assumption
NewTactic intro exact assumption
