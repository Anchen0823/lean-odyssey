import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 1
Title "检查两种可能应答"
Introduction "对布尔应答上的任意命题 P，证明 P 对每种应答成立等价于它分别对假和真成立。"

Statement (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true := by
  Hint "正向分别测试两个应答。"
  Hint (hidden := true) "反向先读入未知应答，再按其构造子选择证据。"
  constructor
  · exact fun all => ⟨all false,all true⟩
  · rintro ⟨f,t⟩ b
    cases b <;> assumption

Conclusion "有限行动集上的全称证书可以用完整的分支表表示。"
