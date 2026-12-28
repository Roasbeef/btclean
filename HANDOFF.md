# Handoff: btcd block structure checks (thread "Prove btcd's block structure checks")

Branch `wip/project-thread-r1lk21`. Written 2026-12-28.

**Merge up to commit 4f0dbba1a.** The commit after it is unfinished work, and some modules
do not build with it.

## Proved on the old pin (btcd 4024e569, Go 1.26.11), up to 681caad98

checkTransactionSanity, checkBlockSanity, checkBlockContext and deploymentState on RV64 and
x86-64, and thresholdStateTransition on RV64.

## Proved again on the new pin (btcd 45552f56, Go 1.26.12), at 4f0dbba1a

* thresholdStateTransition on RV64. It now counts the last window before the timeout, as
  Core does.
* The soft fork state functions on x86-64.
* checkTransactionSanity and checkBlockSanity errors, header context and next difficulty on
  both processors.

No full `lake build` and no audit ran on the new pin.

## Half done: checkBlockContext on the new pin

The new code checks the witness rules with the fast-add flag too, rejects witness data
before segwit, and checks a signet signature when the network has a challenge.

Done in the unfinished commit:
* `BodyContext.witness` holds at every height, and `blockPasses_iff` no longer assumes that
  a block before segwit has no witness data. `ContextRules` is the rule with fast-add.
* `BlockContextOutcome` has three cases (header, pass, fail) on both processors.
* RV64: the errors (with the new `contextError_bare`), lock times and height proofs build.
  `Go/Unsigned.lean` is the premise "no signet challenge" (issue #76).

Left on RV64:
1. `BtcdContextBare.lean.unfinished`: finish the two loop proofs (copy the pattern of
   `BtcdWitnessNone.lean`), rename to `.lean`, import.
2. `BtcdBlockContextWitness`: prove `WitnessPart`. Inactive segwit: `leads_contextBare` from
   0x2fb696 (entered at 0x2fb5b0). Both paths end in the signet tail at 0x2fb65c, which
   needs `Unsigned`.
3. `BtcdBlockContextBody`: addresses moved already. At 0x2fb492 the seconds are now in x6
   and the zero wall word in x7.
4. `BtcdBlockContextStates`: the fast path now goes to the witness part at 0x2fb58c.
   Conclude `ContextRules fast`.
5. Pass `Unsigned` up through `leads_contextVotes`, `leads_blockContext`, `ContextGiven` and
   `Model/RunsBlockContext`.

Then the same on x86-64 (only the outcome type and `BlockPasses` are done there).

## Not mine, and broken on the new pin

* RV64 `Model/Logging` (blocks `Model/Votes` and `Model/RunsVotes`). The headers thread's
  branch `wip/project-thread-bb2339` changes it.
* x86-64 `BtcdAcceptGrow` and `BtcdAcceptErrors`: maybeAcceptBlockHeader changed and needs a
  new proof.

## Assumed or open

* x86-64 thresholdStateTransition is assumed (`ThresholdStep`, issue #73). RV64's
  `BtcdStep*.lean` is the template. x86-64 still needs the checker methods HasEnded,
  Condition, Eligible, Threshold and IsSpeedy.
* checkBlockContext and the soft fork votes are not yet run in one model memory
  (issue #72).
* The signet check (issue #76).
