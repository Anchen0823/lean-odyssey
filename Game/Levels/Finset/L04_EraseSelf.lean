import Game.Metadata
import Mathlib.Data.Finset.Basic

World "Finset"
Level 4
Title "被删除的元素"
Introduction "一条记录声称，被撤回的货物 a 仍在清单中。管理员怀疑它自相矛盾。\n\n`a ∉ s.erase a` 的证明可以从假设 a 仍在删除后的集合中开始，最后推出 False。"

Statement (s : Finset ℕ) (a : ℕ) : a ∉ s.erase a := by
  Hint "先引入成员假设。否定命题此时会变成 False。"
  Hint (hidden := true) "用 `Finset.mem_erase.mp` 取出第一项 a ≠ a，再用 `rfl` 证明 a = a。"
  intro h
  Hint "从 {h} 中取出 `(Finset.mem_erase.mp {h}).1`。它接收什么样的证明才会返回 False？"
  exact (Finset.mem_erase.mp h).1 rfl

Conclusion "错误记录被拒绝。`rfl` 能证明 a = a，而删除后的成员条件要求 a ≠ a；结合起来就是矛盾。"

NewTactic rfl
