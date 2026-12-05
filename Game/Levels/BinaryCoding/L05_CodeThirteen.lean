import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 5
Title "解释低位优先的记录"
Introduction "通信站收到四位测试消息 `[true,false,true,true]`。课程自定义的 `readBits` 按低位优先读取列表：列表头是最低位，后续元素的位权依次增加。\n\n请按位权读出这份记录的数值，并让 Lean 核验结果。注意这与通常从最高位开始书写的二进制字符串顺序相反。"

Statement : readBits [true,false,true,true]=13 := by
  Hint "列表头的位权是 1，之后依次是 2、4、8。"
  Hint (hidden := true) "这里是具体的递归计算，试用 `rfl`。"
  rfl

Conclusion "四个位置的贡献分别为 1、0、4、8，总和为 13。位序必须由编码协议明确规定，否则相同列表可能被解释成不同数值。"

/-- 按低位优先的顺序把布尔列表解释为自然数。 -/
DefinitionDoc OdysseyBits.readBits as "OdysseyBits.readBits" in "二进制编码"
NewDefinition OdysseyBits.readBits
