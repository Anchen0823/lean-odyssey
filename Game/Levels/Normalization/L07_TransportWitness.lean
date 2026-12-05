import Game.Levels.Normalization.L05_SignedCorrectness
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 7
Title "迁移一个满足赋值"
Introduction "档案员已有一份赋值，使前提 p 为真、结论 q 为假。工程师希望将这份反例直接交给规范化后的公式检查器。\n\n正范式保持 p 的真值，负范式翻转 q 的真值，因此原来的赋值应当满足两个范式的合取。"

Statement (p q : Formula) (v : ℕ → Bool) (hp : p.eval v=true) (hq : q.eval v=false) : (Normal.both (p.normalize false) (q.normalize true)).eval v=true := by
  Hint "用 `OdysseyNorm.correct` 将两个范式的求值还原成原公式的求值。"
  Hint (hidden := true) "`simp [Normal.eval,OdysseyNorm.correct,hp,hq]`。"
  simp [Normal.eval,OdysseyNorm.correct,hp,hq]

Conclusion "语义保持意味着反模型中的赋值无需重新编码。它可以原样穿过规范化程序，成为输出公式的满足证据。"
