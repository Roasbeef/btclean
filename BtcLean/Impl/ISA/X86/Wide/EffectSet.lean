import Mathlib.Tactic.Common

/-!
  # The rewriting set of the instruction effects

  Checked claims: none. The file only declares the set `wide_effect`.
-/

/-- The effect of each x86-64 instruction on a state with named parts. -/
register_simp_attr wide_effect
