import GameApi

/-- 把蕴含或全称量词的前提引入上下文。例如 `intro hp` 后，用 hp 引用这个假设。 -/
TacticDoc intro

/-- 用一个类型与目标匹配的证明项关闭目标。例如 `exact h.2` 取合取的右半部分。 -/
TacticDoc exact

/-- 把合取或双向蕴含拆成两个目标，按顺序分别完成。 -/
TacticDoc constructor

/-- 按命题结构拆开假设。用 `rcases h with hp | hq` 分情况，用 `rcases h with ⟨x, hx⟩` 取得见证。 -/
TacticDoc rcases

/-- 选择证明析取的左项。 -/
TacticDoc left

/-- 选择证明析取的右项。 -/
TacticDoc right

/-- 为存在目标提供见证，例如 `use x`。检查剩余目标以补上性质。 -/
TacticDoc use

/-- 按交换环运算规则整理多项式，自动证明多项式恒等式。 -/
TacticDoc ring

/-- 组合多项式等式、不等式与非负事实。把关键事实放在方括号内，例如 `nlinarith [sq_nonneg (x - y)]`。 -/
TacticDoc nlinarith

/-- 在给定线性约束下以线性组合证明目标。 -/
TacticDoc linarith

/-- 用等式改写目标。`rw [h]` 从左到右改写，`rw [← h]` 反向改写。 -/
TacticDoc rw

/-- 给中间结论命名，例如 `have h := sq_nonneg x`，随后可以引用 h。 -/
TacticDoc «have»

/-- 用自反性证明两侧按定义相同的等式，也可以把 rfl 当作证明项。 -/
TacticDoc rfl

/-- 证明集合相等时，可用 `ext b` 转为检查任意 b 的成员关系。 -/
TacticDoc ext

/-- 按某命题的真假分成两个目标，例如 `by_cases h : b = a`。 -/
TacticDoc by_cases

/-- 用上下文中的等式消去一个变量，例如 `subst b`。 -/
TacticDoc subst

/-- 按已知化简引理改写目标。用 `simp [h]` 同时利用局部假设。 -/
TacticDoc simp
