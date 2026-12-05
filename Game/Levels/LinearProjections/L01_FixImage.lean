import Game.Metadata
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

World "LinearProjections"
Level 1
Title "像中的向量都是不动点"
Introduction "给定幂等线性观测，证明像中的任意向量再观测一次保持不变。\n\n相关练习：[压缩产生不可见方向](../ranknullity/7)、[像外恢复值可以不同](../retractions/7)。"

Statement {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hx : x∈LinearMap.range p) : p x=x := by
  Hint "先把属于像写成一个原像见证。输入 `obtain ⟨v,rfl⟩ := hx`。"
  Hint (hidden := true) "代入原像以后正好可以用幂等假设。"
  obtain ⟨v,rfl⟩ := hx
  Hint (strict := true) "从 `idem` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact idem {v}`。"
  exact idem v

Conclusion "像中的向量保留了观测可以检测的全部信息。"

/-- 像中的每个向量都是不动点。 -/
theorem OdysseyProj.fixed {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (p : V →ₗ[K] V) (idem : ∀ v, p (p v)=p v) (x : V) (hx : x∈LinearMap.range p) : p x=x :=
  MyGame.LinearProjections.level1 p idem x hx

/-- 像中的每个向量都是不动点。 -/
TheoremDoc OdysseyProj.fixed as "OdysseyProj.fixed" in "维数与投影"
NewTheorem OdysseyProj.fixed
