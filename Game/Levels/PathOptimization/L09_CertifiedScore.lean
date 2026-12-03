import Game.Levels.PathOptimization.L07_TwoScoreInvariant
import Game.Levels.PathOptimization.L06_AttainOptimum
import Game.Levels.PathOptimization.L05_EveryScoreBounded
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 9
Title "挑战：一次计算交付最优性证书"
Introduction "证明快速算法返回的得分由某个实际合法方案达到，且任何合法方案都不能取得更高分。\n\n证书一方面要给出能达到得分的合法方案，另一方面要覆盖所有竞争方案。 需要回看相关练习时，可打开[一次遍历保存的两个数](../pathoptimization/7)。"

Statement (xs : List ℕ) : ∃ ys, Feasible xs ys ∧ ys.sum=(scores xs).1 ∧ ∀ zs, Feasible xs zs → zs.sum ≤ ys.sum := by
  obtain ⟨ys,ok,h⟩ := OdysseyDP.attain xs
  refine ⟨ys,ok,?_,?_⟩
  · rw [OdysseyDP.pair xs]
    exact h
  · intro zs possible
    rw [h]
    exact OdysseyDP.upper xs zs possible

Conclusion "可执行的得分、可行方案与最优性现已由同一个定理连接。"
