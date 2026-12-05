import Tests.CoreErrorNames.Rows

/-!
  # Export of the measured spends

  Prints every spend of `Tests/CoreErrorNames/Rows.lean` as one tab-separated
  line, the input of `Tests/CoreErrorNames/harness.cpp`. Run by
  `Tests/CoreErrorNames/run.sh` with `lake env lean --run`; not part of the
  `Tests` library.
-/

/-- Print the spends. -/
def main : IO Unit :=
  for s in Tests.CoreErrorNames.spends do
    IO.println s.line
