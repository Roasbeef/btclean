/-!
  # Rule-3 fixture

  The name of the code is not defined here, so Lean makes a variable of it.
-/

namespace Tests.ModuleAuditFixtures

set_option relaxedAutoImplicit true in
/-- A statement about any number instead of one address. -/
theorem code_variable (h : btcdRV64MissingBase = 1) : btcdRV64MissingBase + 1 = 2 := by omega

/-- The same with a harmless name. -/
theorem plain_variable {address : Nat} (h : address = 1) : address + 1 = 2 := by omega

end Tests.ModuleAuditFixtures
