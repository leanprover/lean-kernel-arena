/-!
`many` unfolds `T0` at `4 ^ 7 = 16384` different universe instances.
-/

def T0.{a, b, c, d, e, f, g} (p : Prop) : Prop :=
  (fun _ : Type (max a b c d e f g) => p) PUnit
def T1.{b, c, d, e, f, g} (p : Prop) : Prop :=
  T0.{0, b, c, d, e, f, g} (T0.{1, b, c, d, e, f, g}
    (T0.{2, b, c, d, e, f, g} (T0.{3, b, c, d, e, f, g} p)))
def T2.{c, d, e, f, g} (p : Prop) : Prop :=
  T1.{0, c, d, e, f, g} (T1.{1, c, d, e, f, g} (T1.{2, c, d, e, f, g} (T1.{3, c, d, e, f, g} p)))
def T3.{d, e, f, g} (p : Prop) : Prop :=
  T2.{0, d, e, f, g} (T2.{1, d, e, f, g} (T2.{2, d, e, f, g} (T2.{3, d, e, f, g} p)))
def T4.{e, f, g} (p : Prop) : Prop :=
  T3.{0, e, f, g} (T3.{1, e, f, g} (T3.{2, e, f, g} (T3.{3, e, f, g} p)))
def T5.{f, g} (p : Prop) : Prop :=
  T4.{0, f, g} (T4.{1, f, g} (T4.{2, f, g} (T4.{3, f, g} p)))
def T6.{g} (p : Prop) : Prop :=
  T5.{0, g} (T5.{1, g} (T5.{2, g} (T5.{3, g} p)))
def T7 (p : Prop) : Prop :=
  T6.{0} (T6.{1} (T6.{2} (T6.{3} p)))

set_option maxRecDepth 100000 in
theorem many : T7 True := trivial
