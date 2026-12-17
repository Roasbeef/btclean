import Tests.ValidationCost

/-!
  # The validation cost report

  Prints the tables of `Tests.ValidationCost`. Invoked by
  `lake exe validation-cost`.
-/

/-- Print the report. -/
def main : IO Unit := Tests.ValidationCost.report
