import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 5
Title "在指定点使用全称命题"
Introduction "给定逐点蕴含与处处成立的前提，证明结论也处处成立。\n\n若 `every : ∀ t, P t`，把名字和一个具体的点用空格连成 `every x`，就得到了 P x 的证明。若另一个函数还要接收这份证明，把它用括号括成一项，例如 `f (every x)`。\n\n相关练习：[一侧已被排除](../logic/4)。"

Statement (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) (allP : ∀ x, P x) : ∀ x, Q x := by
  Hint "把目标中的任意点取名为 x，再把两条假设用到同一点。输入 `intro x`。"
  Hint (hidden := true) "从 step x : P x → Q x 出发寻找 P x。"
  intro x
  Hint "`{step} {x}` 把 P {x} 的证明变成 Q {x} 的证明。`{allP} {x}` 正好提供前者。把后一个表达式放进括号，作为前一个的最后一个参数。"
  Hint (strict := true) (hidden := true) "输入 `exact {step} {x} ({allP} {x})`。"
  exact step x (allP x)

Conclusion "使用全称假设等同于向函数提供参数。"
