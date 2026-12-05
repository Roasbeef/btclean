import Tests.CoreErrorNames.Rows
import Tests.CoreErrorNames.CoreV28

/-!
  # Error names compared with a Bitcoin Core v28.0 measurement

  Fifteen of Core's 52 script error codes appear in no Core data file, so the
  rows that check them (`Tests/ScriptErrorCodes.lean`, and the Schnorr spends
  at the end of `Tests/ScriptSpend.lean`) took their expected names from
  reading `interpreter.cpp`. This file compares the same spends with what Core
  itself returns: `Tests/CoreErrorNames/run.sh` ran each spend of
  `Tests/CoreErrorNames/Rows.lean` through `VerifyScript` in a program linked
  against Core v28.0's consensus library and recorded the error name in
  `Tests/CoreErrorNames/CoreV28.lean`.

  The measured file repeats each spend's inputs, so a change to a spend that
  is not re-measured fails here rather than comparing against a stale name.

  Checked claims:

  * the measurement has exactly 36 lines, one per spend in the same order (18
    error-code rows, their 9 controls, 8 Schnorr spends and the empty
    tapscript signature), each with nine fields;
  * every line's inputs equal the spend's inputs as `Rows.lean` builds them;
  * Core's measured name equals the name the existing test read from
    `interpreter.cpp` on every line;
  * the Lean rule returns Core's measured name on every line;
  * the flag names of the Schnorr spends are the consensus flags exactly, so
    `verifyScriptWith` under them is the `verifyScript Flags.all` that
    `Tests/ScriptSpend.lean` runs, and on each Schnorr spend the two give the
    same name.
-/

namespace Tests.CoreErrorNames

open BtcLean BtcLean.Script Tests.ScriptSpend

set_option linter.hashCommand false

/-- The measured lines, split into fields. -/
def measured : List (List String) :=
  ((coreV28Measured.splitOn "\n").filter (· ≠ "")).map (·.splitOn "\t")

/-- Each spend with its measured line: whether the inputs match, Core's name,
and the Lean rule's name. -/
def comparison : List (String × Bool × String × String) :=
  (spends.zip measured).map fun (s, fields) =>
    (s.id, "\t".intercalate (fields.take 8) == s.line, fields.getD 8 "", s.leanName)

#guard measured.length = 36
#guard spends.length = 36
#guard (errorCodeSpends.length, schnorrSpends.length) = (27, 9)
#guard measured.all (·.length = 9)
#guard comparison.all fun (_, inputsMatch, _, _) => inputsMatch
-- Core's measured name is the name read from `interpreter.cpp`.
#guard (spends.zip comparison).all fun (s, _, _, core, _) => core == s.readName
-- The Lean rule returns Core's measured name.
#guard comparison.all fun (_, _, core, lean) => core == lean
-- The Schnorr spends' flags are the consensus flags exactly.
#guard (VerifyFlags.ofNames consensusFlagNames).map (fun v => (v.consensus, v.policy)) ==
  some (Flags.all, PolicyFlags.none)
#guard schnorrSpends.all fun s => s.leanName == taprootSpendName (s.scriptPubKey.drop 2) s.witness

end Tests.CoreErrorNames
