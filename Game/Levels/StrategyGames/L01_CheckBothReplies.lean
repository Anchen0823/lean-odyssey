import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 1
Title "检查两种可能应答"
Introduction "科研竞技场设置了一场两回合对局。对手可以选择 false 或 true，规则 P 表示某个应答是否满足胜利条件。\n\n因为 Bool 只有两个构造子，要证明所有应答都满足 P，只需完整核验这两种情况。反过来，一份全称证明也可以分别用在两个应答上。"

Statement (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true := by
  Hint "正向对全称假设分别传入 false、true。反向引入任意布尔值并分类。"
  Hint (hidden := true) "反向可用 `rintro ⟨f,t⟩ b`，然后 `cases b <;> assumption`。"
  constructor
  · exact fun all => ⟨all false,all true⟩
  · rintro ⟨f,t⟩ b
    cases b <;> assumption

Conclusion "有限行动集的全称证明可以用完整的分支表表示。只检查一个可能应答是不够的，两个方向则说明这种枚举没有遗漏。"
