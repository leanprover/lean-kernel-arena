/-!
A variable plus `2^64`, against the successor of the same variable plus `2^64 - 1`.
One unfolding step of `Nat.add` on the larger literal makes both sides identical.
-/

theorem natLitOffset (x : Nat) :
    x + 18446744073709551616 = (x + 18446744073709551615) + 1 := rfl
