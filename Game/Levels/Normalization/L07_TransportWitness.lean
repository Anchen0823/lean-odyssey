import Game.Levels.Normalization.L05_SignedCorrectness
import OdysseyLogic

open OdysseyLogic

World "Normalization"
Level 7
Title "迁移一个满足赋值"
Introduction "给一个让 p 为真且 q 为假的赋值，证明它能满足 p 的正范式与 q 的负范式的合取。\n\n相关练习：[规范化不会增大树](../normalization/6)。"

Statement (p q : Formula) (v : ℕ → Bool) (hp : p.eval v=true) (hq : q.eval v=false) : (Normal.both (p.normalize false) (q.normalize true)).eval v=true := by
  Hint "把两个范式的求值都换回输入语义。输入 `simp [Normal.eval,OdysseyNorm.correct,hp,hq]`。"
  Hint (hidden := true) "负标记使 q 为假的赋值满足右边。"
  simp [Normal.eval,OdysseyNorm.correct,hp,hq]

Conclusion "同一赋值可以原样穿过这一变换。"
