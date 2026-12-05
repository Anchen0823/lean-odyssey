import Game.Metadata
import Mathlib.Tactic.Use

World "Logic"
Level 5
Title "在指定点使用全称命题"
Introduction "桥的另一端有一排等待检查的路灯。规则说，每盏接通电源的灯都能点亮；记录又说所有灯都已接通电源。\n\n`∀ x, P x` 表示任意 x 都满足 P。任选一个 x，把两条规则用到同一盏灯上即可，不必逐一枚举。"

Statement (α : Type) (P Q : α → Prop) (step : ∀ x, P x → Q x) (allP : ∀ x, P x) : ∀ x, Q x := by
  Hint "先选取任意一个对象，再把两条全称假设用到同一个对象上。"
  Hint (hidden := true) "输入 `intro x` 后，`step x` 的类型是 P x → Q x，`allP x` 的类型是 P x。"
  intro x
  Hint "{step} 用在当前对象上之后还缺少一份 P 的证明。另一条全称假设能提供它。"
  exact step x (allP x)

Conclusion "你对任意一盏灯完成了核验，因此所有灯都满足结论。全称假设可以像函数一样应用于某个对象。"
