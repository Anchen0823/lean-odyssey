import Game.Metadata
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Nat.Basic

World "StrategyGames"
Level 1
Title "检查两种可能应答"
Introduction "对布尔应答上的任意命题 P，证明 P 对每种应答成立等价于它分别对假和真成立。\n\n相关练习：[矛盾前提的模型](../formulasemantics/7)、[交换量词会怎样](../quantifiers/7)。"

Statement (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true := by
  Hint "正向分别测试两个应答。输入 `constructor`。"
  Hint (hidden := true) "反向先读入未知应答，再按其构造子选择证据。"
  constructor
  ·
    Hint (strict := true) "从 `fun` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。"
    Hint (strict := true) (hidden := true) "输入 `exact fun all => ⟨all false,all true⟩`。"
    exact fun all => ⟨all false,all true⟩
  ·
    Hint (strict := true) "先收下前提，再按模式拆出里面的证据。新取出的名字会出现在左栏。输入 `rintro ⟨f,t⟩ b`。"
    rintro ⟨f,t⟩ b
    Hint (strict := true) "按这个对象可能的取值分别证明。处理完一支，左栏会换成下一支的条件。输入 `cases {b} <;> assumption`。"
    cases b <;> assumption

Conclusion "有限行动集上的全称证书可以用完整的分支表表示。"
