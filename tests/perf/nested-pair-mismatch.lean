/-!
The first components of two tuples that differ only in their last component, 24 pairs down.

Nothing is wrong with the theorem: unfolding `first` gives `0 = 0`. Comparing the arguments before
unfolding fails, and how long that takes is what is tested.
-/

def first {α : Type} (p : Nat × α) : Nat := p.1

set_option debug.skipKernelTC true in
theorem nested_pair_mismatch :
    first (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 0) =
    first (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 1) :=
  rfl
