import Game.Metadata
import OdysseyBits

open OdysseyBits

World "BinaryCoding"
Level 5
Title "解释低位优先的记录"
Introduction "读入依次为真、假、真、真的四个二进制位，并验证按低位优先解码的结果是十三。\n\n相关练习：[从相等编码恢复其余位](../binarycoding/4)。"

Statement : readBits [true,false,true,true]=13 := by
  Hint "列表头的位权等于一。输入 `rfl`。"
  Hint (hidden := true) "四个位权依次为一、二、四、八。"
  rfl

Conclusion "位序是编码协议的一部分。"

/-- 按低位优先的顺序把布尔列表解释为自然数。 -/
DefinitionDoc OdysseyBits.readBits as "OdysseyBits.readBits" in "算法与编码"
NewDefinition OdysseyBits.readBits
