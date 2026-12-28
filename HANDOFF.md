# Handoff: btcd block structure checks (thread "Prove btcd's block structure checks")

Branch `wip/project-thread-r1lk21`. Written 2026-12-28.

**Merge the tip of this branch.** Nothing on it is half done.

## Proved on the new pin (btcd 45552f56, Go 1.26.12)

* checkTransactionSanity and checkBlockSanity errors, header context and next difficulty, on
  RV64 and x86-64.
* checkBlockContext on RV64 and x86-64, with the run of `leads_blockContext` in a model
  memory.
* The soft fork state functions on RV64 and x86-64, and thresholdStateTransition on RV64.
  It now counts the last window before the timeout, as Core does.

What changed in checkBlockContext: it rejects witness data before segwit itself, it checks
the witness rules with the fast-add flag too (`ContextRules`), and `blockPasses_iff` no
longer assumes that an early block has no witness data.

Checked by building the changed modules and their users, and `#print axioms` on
`leads_blockContext` and `runs_blockContext` (no `sorryAx`). No full `lake build` and no
run of `Tests/AxiomAudit.lean` on the new pin.

## Not mine, and broken on the new pin

x86-64 `BtcdAcceptGrow` and `BtcdAcceptErrors`: maybeAcceptBlockHeader changed and needs a
new proof.

## Assumed or open

* x86-64 thresholdStateTransition is assumed (`ThresholdStep`, issue #73). RV64's
  `BtcdStep*.lean` is the template. x86-64 still needs the checker methods HasEnded,
  Condition, Eligible, Threshold and IsSpeedy.
* checkBlockContext and the soft fork votes are not yet run in one model memory
  (issue #72).
* The theorems assume no signet challenge (issue #76).
