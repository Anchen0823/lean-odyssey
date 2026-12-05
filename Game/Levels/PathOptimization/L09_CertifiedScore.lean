import Game.Levels.PathOptimization.L07_TwoScoreInvariant
import Game.Levels.PathOptimization.L06_AttainOptimum
import Game.Levels.PathOptimization.L05_EveryScoreBounded
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 9
Title "挑战：一次计算交付最优性证书"
Introduction "科研竞技场要验收最终的路径优化程序。它返回一个最优得分，但验收标准不仅是得到正确数字，还需要证明数字来自合法方案，并且没有其他合法方案能取得更高分。\n\n这是独立综合挑战。请交出题面的存在性见证、合法性、得分一致性和全局最优性证明。"

Statement (xs : List ℕ) : ∃ ys, Feasible xs ys ∧ ys.sum=(scores xs).1 ∧ ∀ zs, Feasible xs zs → zs.sum ≤ ys.sum := by
  obtain ⟨ys,ok,h⟩ := OdysseyDP.attain xs
  refine ⟨ys,ok,?_,?_⟩
  · rw [OdysseyDP.pair xs]
    exact h
  · intro zs possible
    rw [h]
    exact OdysseyDP.upper xs zs possible

Conclusion "递归规格的上界定理排除更好的方案，可达性定理提供合法见证，scores 的不变量则连接可执行代码与规格。三份证书合在一起，完成了从算法实现到最优性证明的闭环。"
