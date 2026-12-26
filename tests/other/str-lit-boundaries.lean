-- String literals at the ends of the ranges that UTF-8 encodes with one, two, three and four
-- bytes, next to the surrogates, and empty. The right sides are code points, not characters, so
-- that a wrong decoder does not change both sides alike.

def ofCodes (l : List Nat) : String := String.ofList (l.map Char.ofNat)

theorem strEmpty : "" = ofCodes [] := rfl
theorem strOneByte : "\x01\x7f" = ofCodes [0x1, 0x7F] := rfl
theorem strTwoBytes : "\u0080\u07ff" = ofCodes [0x80, 0x7FF] := rfl
theorem strThreeBytes : "\u0800\uffff" = ofCodes [0x800, 0xFFFF] := rfl
theorem strNextToSurrogates : "\ud7ff\ue000" = ofCodes [0xD7FF, 0xE000] := rfl
theorem strFourBytes : "𐀀􏿿" = ofCodes [0x10000, 0x10FFFF] := rfl
theorem strNul : "a\x00b" = ofCodes [0x61, 0, 0x62] := rfl
theorem strNulSize : "a\x00b".toByteArray.size = 3 := rfl
