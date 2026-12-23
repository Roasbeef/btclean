# Checking the linked x86-64 code with Rattle

Given a transaction and the clock used to check its lock time, what
value does the processor return to the caller? [`btcd_finality`](RattleBtcd.lean)
and [`core_finality`](RattleCore.lean) answer this question twice. We run
the proof for btclean's small x86-64 machine, then show that
[Rattle](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model)
executes the same bytes through the first `RET`. In both models, control
returns to the saved address, RSP advances by eight bytes, and RAX holds
the Boolean word for `TxBody.isLockTimeSatisfied`. The proof also
identifies the final user memory.

The [P2PKH proofs](#p2pkh) use the same processor model for btcd's
[empty signature](#btcd-empty-signature), the signature encoding check
and [Core's public return](#core-verifyscript-return).
In btcd, Rattle follows both returns to the parser. The proof identifies
which field caused a DER failure and uses an explicit Go runtime contract
to convert the error object. In Core, Rattle issues the last sized delete,
resumes on the service reply and returns the Boolean and status word.

## Replay

From the btclean root, with the usual Lean toolchain and mathlib cache,
run the following commands.

```sh
rev=3237c1496bb7566637d2bacf51c67d8c984d4e56
archive="rattle-$rev.tar.gz"
curl -fL "https://codeload.github.com/anthropics/rattle/tar.gz/$rev" -o "$archive"
bash Verification/ISA/Rattle/replay.sh "$archive"
```

The [script](replay.sh) checks the archive's SHA-256 before extracting
`x86-model/`. The Lean sources use symlinks into its XED tables. The
script prints the temporary build directory, builds the model with
btclean's Lean 4.34.1, and checks each proof with warnings as errors.
The upstream checkout specifies 4.33.1. We leave the sources and both
Lake manifests unchanged. A normal `lake build` doesn't run this replay.
The archive hash is
`4e5d430bc3da0ac290af65d97899923e08cb2941e95258d198666c8b752446f0`.
A different hash requires a fresh source review.

The replay checks a finite set of linked instruction intervals and
byte changes. It also builds Lean theorems quantified over the inputs
and machine states in their hypotheses. For each represented finality
call the proof supplies a positive number of processor cycles. That
count can depend on the input. It works for both tested dialects, every
admitted memory translation and every initial arithmetic flag setting.

## From an instruction to the caller

1. [Decode](RattleFinality.lean) the intervals from btclean's sweep.
   Rattle must consume each entire interval and agree on widths, operands
   and displacements. We identify DS and SS for flat addresses and keep
   FS separate. This covers 41 btcd instructions and 35 Core instructions.
   Both long-mode configurations enable SSE, SSE2, CMOV and the CET IBT
   feature. We vary the CPU vendor between Intel and AMD.
2. [Fetch and execute](RattleCycleRAM.lean) the instruction. Rattle's
   decoder asks for bytes at RIP. The proof answers each request from
   the mapped image, then checks the register, flag and memory effects
   of the decoded instruction. We require the result for every allowed
   answer to a nondeterministic request, including undefined flags.
3. [Compose](RattleRun.lean) the processor cycles. Each call to
   `instructionCycle.run` starts with the registers and physical memory
   that the preceding call produced. `Realizes` relates the instruction
   pointer, the sixteen general registers from RAX through R15, the
   conditions btclean's flags determine and every user byte.
   [`PairedReturn`](RattleTrace.lean) follows the checked path through
   its first return. [`ProcessorReturn`](RattleReturn.lean) reads the
   result directly from Rattle's registers and RAM.

The caller supplies a mapped function, readable inputs, a writable
stack frame, the ABI representation of the arguments, and a saved return
address outside the function. The btcd helper spills RSI at `RSP + 40`.
Core accepts a load bias for the code, requires aligned data and saves
the guard at `FS + 40` to `RSP - 16`. The frame and guard are disjoint, so the
guard survives the store. The [coverage check](RattleCoreCoverage.lean)
decodes the call to `__stack_chk_fail` at offset 119. The
[frame proof](RattleMemoryCoreAlignment.lean) rules out that call on
every prefix before the first return. The other 34 instructions have
dispatch proofs.

## P2PKH

### A truncated first push

[`FullTruncated.agree_four_of_weight`](RattleFullTruncatedFour.lean)
ties Core's x86-64 return to the four client results. The scriptSig
can occupy all 10,000 bytes in a [separate allocation](RattleFullTruncated.lean).
The first token read fails, so the verifier never executes the locking
script. This covers every P2PKH output. The joint result requires a
locking script of at most 10,000 bytes with length different from 23.

The checked caller reaches the instruction after the first reader call.
Rattle then retires 54 instructions in two consecutive runs. They share
the same intermediate state and physical RAM.

| Cycles | Path | Observation |
|---:|---|---|
| 30 | [EvalScript from +533](RattleTruncatedEvalObserved.lean) | The failed test reaches the four-byte [store of 15](RattleTruncatedStoreStep.lean) and returns to VerifyScript at +324. |
| 24 | [VerifyScript from +324](RattleTruncatedObserved.lean) | The null stack takes the direct cleanup path. The second guard passes and RET returns zero to the caller. |

The [interpreter](RattleTruncatedEvalChanges.lean) and
[verifier](RattleTruncatedChanges.lean) controls change one byte at
38 and 15 sites respectively. The decoder checks cover both processor
configurations. The Rattle trace starts after GetScriptOp. The linked
btclean execution supplies the preceding instructions.

### A truncated push after a nonempty prefix

[`FullSuffix.agree_suffix_four_of_weight`](RattleSuffixFour.lean)
uses the x86-64 Core return from the [four public calls](../../../BtcLean/Impl/ISA/Spend/FullSuffixFour.lean).
The selected scriptSig has 1 to 1,000 complete pushes of 1 to 520
bytes each, followed by an incomplete token. Each script fits in
10,000 bytes. The four-way result excludes 23-byte locking scripts.
[`core_suffix`](RattleSuffixSelected.lean) covers that length for Core.

The interpreter returns zero with the pushed items still on the stack.
In [seven cycles](RattleSuffixDispatch.lean) from `VerifyScript+324`,
Rattle takes the failure branch and loads the two stack bounds.
The checked btclean trace continues from the first comparison at +750
through the individual payload releases.

Rattle resumes at +798 on the state after the last payload release.
[Eleven cycles](RattleSuffixRequest.lean) reach the first sized delete
on that iteration. RSI counts 24 bytes per allocated slot, including
unused slots. The [service reply](RattleSuffixService.lean) preserves
RAM and pops the link to +836. [Twelve cycles](RattleSuffixCycles.lean)
then restore the caller and return zero to 0x5000 with status 15 in
physical memory. The service implementation and the payload loop
remain outside the Rattle runs.

Both decoder configurations accept the [reversed branch](RattleSuffixChanges.lean)
under its own decoding. With AL zero, btclean takes the linked JE to
+736 and falls through to +339 on the changed JNE.

### Core VerifyScript return

[`core_release_of_weight`](RattleReleaseSelected.lean) starts from a
selected input in a weight-bounded block. Its scriptSig contains two
complete pushes of 1 to 520 bytes each. The spent output commits to
a 20-byte key hash. The coins follow the transaction's input order.
WITNESS requires P2SH. The theorem keeps the [object representation](../../../BtcLean/Impl/ISA/Core/SecpObjects.lean)
contract and allows arbitrary [scratch memory](../../../BtcLean/Impl/ISA/X86/VerifyUnlockLegacyScratch.lean).
It makes no assumption about the key hash matching, the key shape,
DER validity or the signature result.

The [linked Core proof](../../../BtcLean/Impl/ISA/X86/VerifySavedPairShapePublic.lean)
reaches the hash comparison and supplies the selected branch.
[`retire_pair`](RattleVerifyReached.lean) reconstructs the last part
of that path. It keeps the final array request and the exact response
used by the epilogue. [`RetiredPair.checked`](RattleVerifyPair.lean)
projects this witness back to the linked return. The earlier interpreter
steps and individual payload releases use btclean's machine and the
existing service contracts.

[`release_call`](RattleReleaseRequest.lean) starts at `VerifyScript+798`.
In eleven cycles the processor advances past the last 24-byte header,
reads the capacity pointer and subtracts the array start. The CALL
pushes the eight-byte link to +836 and reaches the linked sized delete
with the four-slot array in RDI and its 96-byte size in RSI.
[`ArrayObserved`](RattleReleaseService.lean) reads the capacity and
link from physical RAM and checks them against the actual registers.

The [existing service](../../../BtcLean/Impl/ISA/X86/VerifySequencePoolService.lean)
leaves memory unchanged, sets RAX to zero and resumes at the stack
link. [`ArrayCall.responded`](RattleReleaseService.lean) reads the
physical link, advances RSP and realizes that reply. The response may
choose new arithmetic flags. The service contract accounts for the
external call's effects. Its internal instructions are outside the proof.

[`verify_retire`](RattleVerifyRetire.lean) starts at `VerifyScript+836`
in the mapped image. It reads the saved canary, subtracts the word at
`FS:[40]` and proves the branch to the failure handler is untaken.
The processor restores the stack, copies R12D to EAX, pops six saved
registers and executes `RET` at +872. The [byte checks](RattleVerifyChanges.lean)
change one byte at a time at thirty sites across all 23 instructions.
Both decoder configurations reject each change as a match for the
original instruction.

[`ReleaseCycles`](RattleReleaseCycles.lean) uses the same physical
RAM across the two runs. It covers both tested CPU configurations,
every page-aligned translation offset and all arithmetic flags on
entry and on resumption. Every resolution of the RAM requests
restores the caller's saved registers, advances the incoming RSP by
eight and returns to 0x5000 with user memory unchanged from the delete
response. A completion exists at each boundary. The shorter
[`core_verify_of_weight`](RattleVerifySelected.lean) gives a separate
execution starting at +836.
RAX equals one exactly when `Script.scriptCheck` accepts. Reading the
four status bytes in physical memory gives zero exactly in that case.

The status identifies the first rejection. A wrong key hash gives 11.
When DERSIG requires a strict encoding, a malformed signature gives 23.
A false result gives 2. If the result is true and the witness is
unexpected, the caller sees 42.

For any of the four pushes of an empty signature,
[`core_zero_release_of_weight`](RattleZeroSelected.lean) follows the
same delete and return from a selected input. The two branches
disagree on the status even though they both clear RAX. A matching
key hash gives 2. A mismatch gives 11 and also requires deleting
the public key. [`RetiredZero`](RattleZeroRetired.lean) records which
allocations the caller released. The proof covers every permitted
reply to the last delete and constructs a run that reaches the caller.

### btcd empty signature

An empty signature and a matching public key reach CHECKSIG with two
items on the stack. The opcode succeeds and leaves a single false
item. The interpreter sees that item and rejects the spend. Confusing
the handler's nil error with the final verdict would accept this input.

[`btcd_empty_signature_of_weight`](RattleEmptySelected.lean) starts from
an input of a transaction in a block that meets the weight bound. Its
scriptSig consists of OP_0 and one nonempty key push. The key hash
matches the P2PKH output and no earlier witness check rejects. The
btcd constructors and hash and equality checks reach the same handler
for every permitted scratch reply.

[`empty_execute`](RattleEmptyExecute.lean) connects the linked run to
68 Rattle cycles on each processor configuration. The segment starts
after the second pop. The write barrier is disabled.

| Cycles | Code | Effect |
|---:|---|---|
| 21 | `opcodeCheckSig` | Save the operands and call the key checker. |
| 16 | `checkPubKeyEncoding` | Read the flags and return to the nil test. |
| 25 | `opcodeCheckSig` | Store the false item and return to the dispatcher. |
| 6 | `dispatchOpcode` and `executeOpcode` | Return to `Step`. |

After the first 62 cycles, [six physical RAM reads](RattleEmptyObserved.lean)
recover the main stack's pointer, length and capacity, and the three
zero words of the empty item. RAX and RBX are zero. The linked caller
continues from the end of the 68 cycles to the public `Execute` return
at `0x5000` with `ErrEvalFalse` (10). The result agrees with
`scriptCheck` on the selected input.

[`btcd_zero_push_signature_of_weight`](RattleZeroPushSelected.lean)
also covers PUSHDATA1, PUSHDATA2 and PUSHDATA4 with a length of zero.
After the first 21 cycles, [the call](RattleZeroPushObserved.lean)
exposes a difference between the four encodings. OP_0 supplies a nil
slice. Each longer push supplies a pointer to the start of the key
token and the remaining capacity in the input buffer. We recover
all three words from physical RAM along with the return address,
and read the key slice from RBX, RCX and RDI. The subsequent length
test gives the same false item in all four cases.

[Decoder controls](RattleEmptyChanges.lean) change one byte in each of
the 68 instructions. Both configurations reject the original operand
description. Changing the barrier comparison's immediate from zero to
one still decodes in both. Running the new comparison and branch on
a zero word reaches offset 2941. The original reaches offset 2954.

### btcd signature encoding

[`btcd_service_of_weight`](RattleEncodingServiceSelected.lean) starts
from a selected P2PKH input in a weight-bounded block. Its scriptSig
contains two complete pushes. The ordered list of coins supplies the
spent output. If WITNESS is enabled, the theorem assumes P2SH too.
The existing linked proofs handle an unexpected witness and a wrong
key hash. For a matching key, they supply the actual parser call and
signature check under every admitted choice of earlier scratch memory.

[`btcd_encoding_service`](RattleEncodingService.lean) starts Rattle
at the x86-64 encoding method entry. With DERSIG clear, the checker
skips the strict byte tests. With DERSIG set, it returns nil or
selects one of 15 error constructors.

* On failure, [seven instructions](RattleSignatureBox.lean) store the
  error code and string header, pass the type descriptor and object
  pointer, and call `runtime.convT`. Each site pushes a distinct link.
  [`first_call_fault`](RattleClassifiedLink.lean) proves that this link
  identifies the exact fault selected by `DerFailure.classify` on the
  original signature bytes.
* To compare the two traces at their first call, the
  [prefix proof](RattleFirstCall.lean) temporarily excludes instruction
  fetches at the first byte of `runtime.convT`. The CALL can reach that
  address. The checker occupies a disjoint range. Erasing the extra
  fetch check preserves each step under the original permissions.
* The [conversion model](RattleBoxPhysical.lean) reads the physical
  request left by that CALL. It copies 24 bytes, spills the arguments,
  allows arbitrary private stack scratch and reads the return address
  from the stack. The proof assumes that service effect. It does not
  execute the runtime's instructions.
* On the same processor and RAM mapping, the [epilogue](RattleErrorReturn.lean)
  takes five or six instructions through `RET`. Every choice of scratch
  and reply arithmetic flags yields the saved parser frame, the error
  interface and [all three words](RattleBoxReply.lean) of the heap copy.
  [Fifteen byte changes](RattleBoxChecks.lean) exercise the constructor,
  CALL and return checks.

[`btcd_der_failure_of_weight`](RattlePublicSelected.lean) follows the
matching branch to the public x86-64 `Execute` return. It assumes no
unexpected witness, DERSIG enabled and a non-strict signature body.
The theorem identifies one fault on the original bytes for every
admitted choice of processor flags and service scratch. If the fault
is already known, `btcd_der_public_of_weight` takes the classifier
equation directly.

The [linked continuation](../../../BtcLean/Impl/ISA/X86/EngineWitnessDerPropagation.lean)
uses the exact parser state reached by the Rattle epilogue. It runs
btclean's x86-64 semantics with explicit allocation and type assignment
services. The public nil test agrees with `scriptCheck`, which returns
false. [The result](RattlePublicError.lean) equates RAX, RBX and all
three error words across the two returns. [A separate check](RattlePublicChecks.lean)
extracts witnesses from both processor runs and compares the public
object with the physical request. The string fields are its linked
address and length. The proofs do not read the message text.

On the btcd path, Rattle covers the x86-64 encoding method. The earlier spend,
the RV64 length checkpoint and the successful continuation to key parsing
use btclean's linked proofs. A nil encoding error alone cannot establish
that the signature verifies or that the full Script accepts the spend.

### Parser call and return

[`btcd_parser_encoding`](RattleEncodingObserved.lean) starts at the
call to `(*Engine).checkSignatureEncoding` made by
`parseBaseSigAndPubkey`. It takes the verifier call, the parser call,
the encoding request and the original two pushes as inputs.
[Six instructions](RattleEncodingEntry.lean) set up the frame and make
two writes. The verification flags select the checks to perform.

* Success takes either [five-instruction epilogue](RattleEncodingNil.lean)
  through `RET`. Control returns to the parser at offset 269 with a nil
  error interface in RAX and RBX, the saved RBP and the caller's RSP.
* A DER failure reaches one of 15 error constructors. This intermediate
  theorem records the arguments and frame there. The
  [service proof](RattleEncodingService.lean) continues from that instruction.

[`ParserEncoding.observe`](RattleEncodingObserved.lean) reads both
outcomes from Rattle's registers and translated RAM. Both paths preserve
the link and the saved hash type. [Twelve byte changes](RattleEncodingChecks.lean)
exercise the frame, nil-return and `RET` checks. A successful encoding
still requires signature verification.

### Signature body

[`btcd_signature_encoding`](RattleEncodingProcessor.lean) relates the
processor's RIP to [`checkSignatureEncoding`](../../../BtcLean/Script/Interpreter/Signature.lean)
for every nonempty signature, including its hash type. The linked
checker sees a body one byte shorter. The receiver holds
`Spend.btcdFlagArgument flags`, so DERSIG selects the strict checks
and the LOW_S policy bit is clear.

* RIP reaches offset 1313 exactly when DERSIG is clear.
* RIP reaches offset 1323 exactly when DERSIG is set and the strict
  encoding test passes. These are the two successful exits.
* RIP reaches one of the [15 error sites](RattleIntegerFrame.lean)
  exactly when Script reports `sigDer`.

### How the processor reads the signature

[`btcd_signature_header`](RattleSignatureReceiver.lean) starts after
the stack setup at offset 23 of `(*Engine).checkSignatureEncoding`
(`0x78b800`). The processor reads four bytes of verification flags
from the aligned receiver. Bits 6, 7 and 11 select whether to read
the signature. If all three are clear the machine reaches offset 1313
in seven cycles without reading the signature.

For each nonnegative Go length, the following table counts cycles
from offset 47. Add one for the receiver read and two, four or six
for the flag tests.

| Body check | Next offset | Cycles | Read permission on signature |
| --- | ---: | ---: | --- |
| Shorter than eight bytes | 1249 | 2 | None |
| Longer than 72 bytes | 1185 | 5 | None |
| Wrong sequence tag | 1121 | 7 | Byte zero |
| Wrong encoded length | 1058 | 12 | First two bytes |
| Continue to the first integer | 105 | 12 | First two bytes |

The two bytes may span pages. [Seven controls](RattleSignatureChecks.lean)
change one byte each and check that both CPU configurations reject
the altered instruction as a match for the original.

[`btcd_signature_decision`](RattleSignatureDecision.lean) next checks
both DER lengths and the first integer tag. The signed bounds put
the indexed read of the second length inside the caller's slice.
The processor reaches offset 179 in 31, 33 or 35 cycles when all
these checks pass. [The integer checks](RattleIntegerJoin.lean)
reject empty, negative and overpadded integers and enforce the second
tag. [The Script proof](RattleEncodingScript.lean) connects the
result to the predicate on the full signature.
[Seven more controls](RattleIntegerChecks.lean) check the changed
integer operands and destinations.

### Individual comparison branches

[The comparison proof](RattleDecisions.lean) uses both decoders on
these instructions. The offsets are relative to the pinned symbol.
Addresses use the linked image base before relocation.

| Symbol | Offset | Condition for taking the branch | Destination |
| --- | ---: | --- | --- |
| btcd `checkSignatureEncoding` | 47 | Signed RCX < 8 | `0x78bce1` |
| btcd `checkSignatureEncoding` | 64 | Signed RCX > 72 | `0x78bca1` |
| Core `BuildSignatureScript` | 124 | Unsigned EAX > 28 | `0x5358b0` |

The comparison theorem covers arbitrary 32-bit and 64-bit operands
whenever btclean defines the condition. The three linked cases
instantiate that result with the decoded register and immediate.
In 64-bit mode, the two executions start at the specified PC with
the 16 general registers RAX through R15 in agreement. Rattle’s R16
through R31 are unconstrained. btclean uses the corresponding slots
for XMM storage. btclean executes both instructions. Rattle dispatches
them with RIP advanced past each instruction. Both select the same
next PC. If the branch is taken, the proof checks that its destination
is canonical for either LA57 setting and records the
`discardRewritten` fence before the register update.

These two-instruction results check dispatch on the pinned byte pairs.
The selected btcd proof above supplies the caller, fetches and actual
signature bytes. The isolated Core comparison still needs that link.
Core compares the size of the encoded push. Interpreting EAX as the raw
signature length would shift the boundary by one for a short direct push.

## Controls and assumptions

Truncating an immediate and adding a trailing byte both fail exact
decoding. Reversing the first jump condition decodes as JGE and fails
the JL check. Changing the index scale of a btcd load from eight to
four yields a legal instruction that reads a different word. The
[control](RattleMemoryControl.lean) checks the operand in both Rattle
decoders. For the sample memory, btclean's machine returns 0 in RBX
instead of 1.

[`Ordinary`](RattleCycleBase.lean) specifies a flat 64-bit user-mode
state without active shadow stacks, branch tracking, breakpoints or
pending traps. [`entryRegs`](RattleCycleEntry.lean) supplies such a
state, including the caller's direction flag. The correspondence checks
FS against the user base when a proof needs TLS.

[`RamRun`](RattleMemoryRun.lean) is a finite responder for Rattle's
instruction trees. A user address `a < 2^47` translates to `bias + a`
for one fixed multiple of 4096. This physical offset is independent
of Core's code load bias. Fetches and loads read the current array.
Plain stores update it before the next request. Each Boolean choice
and every in-range numeric reply must lead to a result.
`RamRun.result` supplies a witness. Exits and unsupported requests
have no rule. The linked trace checks fetch and data permissions.
Page walks, devices, concurrent writers and scheduling are outside
this model.

[`#assert_axioms`](../../../Tests/AxiomCommand.lean) checks each
registered result's transitive dependencies. It allows `propext`,
`Classical.choice`, `Quot.sound` and the natively checked LRAT
certificates recorded by `bv_decide`. The btcd finality and encoding
service theorems need only the first three. `core_finality` inherits
two certificates from the linked Core proof. `btcd_service_of_weight`,
the two public DER theorems and `btcd_empty_signature_of_weight`
inherit the same six from CompactSize, tokenization and RV64 proofs.
The 68-cycle proof in `empty_execute` uses only the first three axioms. The measured request, service and return
proofs (`release_call`, `ArrayCall.responded`, `ArrayCall.execute`,
`verify_retire` and `RetireRun.observe`) use only standard Lean axioms.
`core_verify_of_weight` and `core_release_of_weight` inherit the same
24 native certificates as Core's linked `existsPairReturn_of_weight`.

Finality checks a transaction's lock time. Checking an input's Script
verdict requires the rest of the interpreter, including the calls that
implement `OP_CHECKSIG`. The P2PKH fragments above cover only the
stated branches. Rattle's [hardware claim](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/x86-model/x86/docs/CLAIM.md)
has its own assumptions. These results relate two Lean machines.
