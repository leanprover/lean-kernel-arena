/-
Beta reduction under binders, on normal forms that share nothing. How fast
does the checker reduce?

From the `conv_eval` benchmark of András Kovács' smalltt, whose `NatConv`
entry compares Church numerals.
-/
set_option maxRecDepth 1000000

def CNat : Type 1 := ∀ (X : Type), (X → X) → X → X

def cmul (a b : CNat) : CNat := fun X s => a X (b X s)

theorem kernel_church_numerals :
    cmul (fun X s z => by (iterate 120 apply s); exact z)
      (fun X s z => by (iterate 121 apply s); exact z) =
    cmul (fun X s z => by (iterate 121 apply s); exact z)
      (fun X s z => by (iterate 120 apply s); exact z) := by rfl
