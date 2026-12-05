import Game.Metadata
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 1
Title "像中的向量都是不动点"
Introduction "导航高塔的最后一组设备是线性投影。它将向量转换成可观测部分，且重复观测不会改变已经得到的结果。题面的幂等条件 `idem` 正是 p(p v)=p v。\n\n先核验像空间中的向量是否都是固定点。像成员证明意味着存在某个 v，使 x=p v。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hx : x∈LinearMap.range p) : p x=x := by
  Hint "从 hx 中取出原像见证，并用该等式替换 x。"
  Hint (hidden := true) "`obtain ⟨v,rfl⟩ := hx` 后，`exact idem v`。"
  obtain ⟨v,rfl⟩ := hx
  exact idem v

Conclusion "像中的每个向量再次投影都保持不变。与一般线性映射不同，幂等性让投影的像恰好成为它的固定空间。"

/-- 像中的每个向量都是不动点。 -/
theorem OdysseyProj.fixed {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hx : x∈LinearMap.range p) : p x=x :=
  MyGame.LinearProjections.level1 p idem x hx

/-- 像中的每个向量都是不动点。 -/
TheoremDoc OdysseyProj.fixed as "OdysseyProj.fixed" in "维数与投影"
NewTheorem OdysseyProj.fixed
