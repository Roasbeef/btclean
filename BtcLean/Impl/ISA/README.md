# Linked instructions

The block rule reads the symbol at the PC in the goal. We give it a mapping
and, where needed, an offset at which two paths join. It computes a candidate
block. Lean checks the complete decode before using the candidate in a proof.

## RV64

Checked claims:

* [Fetch](RV64/Fetch.lean) proves in `step_of_decodeAt` that a decode within a
  mapped symbol gives a step fetching from the same memory as data loads.
* [Acquire](RV64/Acquire.lean) identifies the writer cache load
  at +108. `atomic_only` excludes every other atomic operation and
  `acquire_effect` retains the naturally aligned eight-byte read check.
  The [Sail check](../../../Verification/ISA/SailCheck.lean) requires
  reservable RAM and a single-hart memory snapshot.
* [Access](RV64/Access.lean) proves in `checked_of_decodeAt` that an aligned
  in-bounds decode from executable bytes and a permitted data access give
  a checked step. `CheckedTrace.frame` preserves each non-writable byte.
  `CheckedTrace.reaches` recovers the original execution relation.
* [Call](RV64/Call.lean) proves in `Returns.call` that a JAL or JALR writing
  x1 and a finite callee preserve the caller's bytes outside the callee's
  writable region. The callee proves which registers it saves and that it
  returns to the link address. `Returns.loop` composes
  iterations with a decreasing natural measure into a finite return.
* [Block](RV64/Block.lean) proves in `finishes_block` that discharging the
  continuation gives a finite execution ending in a retired four-byte RET.
  `finishesC_block` separately requires a two-byte C.JR x1.
  `arrives_block` gives the finite trace to an intermediate state.
  A store ends the block. The next block needs a mapping of the updated memory.
  With a permission map, `returns_block` and `returnsC_block` require
  an aligned executable image and permission for every data access.
  Both rules check that the selected return decodes as JALR x0,x1,0.
  `checked_arrives_block` also checks the fetch and data permissions up
  to an intermediate state such as the entry to a runtime function.
* [Replay](RV64/Replay.lean) retains the latest byte written at
  each address in a finite map. `Replay.state_start` recovers the
  input state. `Replay.next_eq` proves that each cached step has
  exactly the architectural effect of `RiscV.step`, including
  instruction fetch from modified memory and decode failure.
* [X86.Replay](X86/Replay.lean) reads the bytes written by each
  instruction from the architectural post-state. `Replay.state_start`
  and `Replay.next_eq` prove that the initial state and each step
  agree with the x86-64 machine, including both lanes of a vector
  store and any failure to decode or execute.
* [BlockWindow](RV64/BlockWindow.lean) proves in `checkedWindow`
  that a complete block decoded from up to 64 bytes at the current
  PC has a checked trace in the original symbol. The kernel checks
  the slice and decode. The tactic `rv_window` supplies both.
* [Path](RV64/Path.lean) proves `arrivesWith_block` for intermediate
  paths with or without a permission map. The same decoded blocks
  establish both forms of [capacity selection](RV64/GetOpCapacity.lean)
  and the two [payload copies](RV64/GetOpCopy.lean). With a map,
  `GetOp.checkedCopyGrowth` and `GetOp.checkedCopyReuse` check every
  byte read and written while copying a positive-length push.
* [GetOp.checkedGrowth](RV64/GetOpCheckedGrowth.lean) follows the
  [allocation and copy](RV64/GetOpCheckedGrow.lean), [optional sized
  delete](RV64/GetOpCheckedRelease.lean) and vector update. The pointer
  returned in a0 is the one installed in the header. Under the two
  runtime contracts, the payload matches the input before allocation.
  [BufferAccess](RV64/GetOpBufferAccess.lean) covers the linked code,
  aligned stack slots and vector header.
* [FinalityDecode](RV64/FinalityDecode.lean) proves in `same_finality_bytes`
  that the two btcd finality symbols have identical bytes at different
  addresses. `btcd_decode_counts` and `core_decode_counts` check the complete
  162-byte and 114-byte symbols respectively.
* [Window](RV64/Window.lean) proves in `decode_window` and `countSuffix_eq`
  that scanning the remaining bytes agrees with indexing the full image.
  [TokenizerDecode](RV64/TokenizerDecode.lean) checks the entire fork
  scanner and tokenizer in `scan_decode_counts` and `next_decode_counts`.
  The same checks cover Core's parser and sigop counter in
  `getOp_decode_counts` and `sigOps_decode_counts`. ADDW and SUBW
  sign-extend the low 32 bits. The compressed forms in these symbols
  include C.SW and C.SUBW.
  These checks include the error paths and make no reachability claim.
* [TokenizerTables](TokenizerTables.lean) proves in `live_rv64` and
  `live_amd64` that all 256 live records and success flags match the Lean
  framing and OP_SUCCESS rules on both fork targets. Each theorem assumes
  the linked bytes remain mapped and the initialized pointer names the table.
* [Finality](RV64/Finality.lean) proves in `returns_isLockTimeSatisfied` that
  any mapped copy of the btcd symbol returns the lock-time verdict for the
  represented transaction and context. `both_layouts` instantiates the same
  contract at the release and fork addresses. Each call spills one word and
  preserves all registers outside the original write set.
  `checked_both_layouts` checks the same paths with executable text,
  readable input fields and a writable spill. [Need](Need.lean) lets both
  architectures use one proof for the functional and checked statements.
* [Tokenizer](RV64/Tokenizer.lean) proves `returns_one_of_barrier_disabled`
  and `returns_one_of_barrier_room` for the release image. A live one-byte
  token returns true, publishes the selected opcode and an empty data slice,
  and advances the cursor and ordinal. With the barrier enabled, the proof
  follows both entry stubs, reserves three pointer slots and fills them.
  A full buffer remains outside this theorem.
* [Trampoline](RV64/Trampoline.lean) proves `gcWriteBarrier2`,
  `gcWriteBarrier3`, `concatstring4` and `convT` for the fork's RV64
  linker trampolines. Each reaches the pinned runtime entry, preserves
  the return address and memory, and uses only x31 as scratch.

Why it matters: A block can contain transactions that are too early to spend.
The proof connects the finality decision to the actual btcd loop over inputs.
The tokenizer proofs connect the first successful token path to `Token.read`.
It uses the local successful-access model. The separate
[Sail comparison](../../../Verification/ISA/SailCheck.lean) checks the decoded
operations, widths and effects. The [Script return proofs](../../../Verification/ISA/SailScript.lean)
pair the Core reader and stopped or successful btcd tokenizer with
Sail. The [count proof](../../../Verification/ISA/SailSigOps.lean)
also pairs calls to the adjacent reader. All three use ordinary
user RAM. The [constructor example](../../../Verification/ISA/SailParserExample.lean)
pairs both parser calls and their tokenizer steps on the same
checked OP_1 input. The [scanner](../../../Verification/ISA/SailScan.lean)
also pairs early success and exhaustion. The
[Execute proof](../../../Verification/ISA/SailExecute.lean)
pairs the instructions from the returned engine to the last
push's depth check. The [excess proof](../../../Verification/ISA/SailExecuteLimit.lean)
also reaches the next check with 1,001 items. The
[ordinary return](../../../Verification/ISA/SailExecuteReturn.lean)
and [depth rejection](../../../Verification/ISA/SailExecuteOverLimit.lean)
pair the constructor and the full public Execute path around the
explicit Go responses. Full Script verification remains open.
See the [replay instructions](../../../Verification/ISA/README.md).

## x86-64

The decoder follows the [AMD64 instruction format](https://docs.amd.com/api/khub/documents/j44LvPXzuuXgM0WyHKQfeQ/content#page=55)
for the long-mode forms in the finality, scanner and tokenizer symbols.
It handles REX register extensions, ModRM and SIB addressing, FS overrides
and displacements relative to the end of an instruction. The Go prologue
uses [MOVUPS](https://docs.amd.com/api/khub/documents/68GKiN0gMEd6bMddsmhPwg/content#page=159)
to store two consecutive words from XMM15. Its low and high halves occupy
register file indices 46 and 47. A caller must establish their initial values.
Core's parser uses [byte stores](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf#page=769)
and [multi-byte NOPs](https://cdrdv2-public.intel.com/868141/253667-089-sdm-vol-2b.pdf#page=168).
Its [JS branch](https://www.felixcloutier.com/x86/jcc) tests the sign of
the width-limited result even if subtraction overflows. The counter
uses [ADD](https://www.felixcloutier.com/x86/add) with a memory source.
The [P2SH stack copy](X86/SpendDecode.lean) moves RCX into XMM0
with MOVQ and duplicates the low 64 bits with PUNPCKLQDQ. The
decoder accepts register operands for these two forms.
[Verify.saveByte](X86/VerifyCopyReady.lean) checks the two
allocation requests and the copy of a one-byte stack element.
The original and saved stacks have separate headers and buffers.
[Verify.reachSavedNumber](X86/VerifySavedCall.lean) starts at the
verifier entry. With P2SH enabled and a single OP_1 through OP_16
in scriptSig, both stacks hold the encoded number when Core calls
the interpreter with the original locking script pointer.
[Verify.decideSavedNumber](X86/VerifySavedDecision.lean) checks
the second return with an empty locking script. Core branches on
the selected input's `scriptCheck` result with both stacks live.
[Verify.returns_savedEmpty](X86/VerifySavedSpend.lean) follows both
branches through the optional status, all four delete requests
and the return to the caller.
[VerifySavedWitness.savedRun](X86/VerifySavedWitness.lean) supplies
the full entry and runtime for one OP_1 unlocking script with only
the P2SH flag enabled. The first of three inputs succeeds.

The Go constructor's clearing loop uses the zero flag after a 32-bit
decrement. The parser tests and stores 16-bit values and uses MOVUPS
loads, which share the unaligned 128-bit load operation with MOVDQU.
The indexed jump in the dispatcher requires eight readable bytes.
The branch checks for functions with only direct jumps reject both
memory and register targets.

Checked claims:

* [Decode](X86/Decode.lean) proves `decodeAt_first`. The width computed from
  the symbol is also the first successful incremental decode.
* [Fetch](X86/Fetch.lean) proves in `fetch_of_decodeAt` that the actual bytes
  fetched from any mapped copy at the given offset give that same operation
  and length. No extra readable bytes are required after the instruction.
* [Boundaries](X86/Boundaries.lean) proves `sweep_step`. The streaming
  check advances according to the decoder used for memory fetch.
  `btcd_boundaries` and `core_boundaries` check every jump in both finality
  symbols. Core has one call to the linked address `0x59c40`.
* [Opcode](X86/Opcode.lean) proves `checked_boundaries` for the 853
  instructions of the btcd dispatcher and its 256 absolute targets.
  `read_target` connects each mapped pointer to the pinned bytes.
  `target_low` proves every destination is a low canonical address.
  `jump` follows the checked load and branch for any opcode byte, and
  `constant_targets` identifies both handlers for the constant scripts.
* [TokenizerDecode](X86/TokenizerDecode.lean) proves `scan_boundaries` and
  `next_boundaries`. Every jump in the 47-instruction scanner and
  304-instruction tokenizer lands on an instruction start. One of the
  two scanner calls targets the linked entry of Next.
  `getOp_boundaries` and `sigOps_boundaries` check every local branch
  and identify each direct call in Core's 183-instruction GetScriptOp and
  75-instruction GetSigOpCount. The latter calls the former at its entry.
* [Machine](X86/Machine.lean) and [Block](X86/Block.lean) prove in
  `step_of_decodeAt` and `finishes_block` that the block continuation
  gives a finite execution ending in a fetched one-byte RET.
  `arrives_block` also lets us stop at a join and reuse the prefix.
* [Access](X86/Access.lean) checks the consumed instruction bytes,
  the memory operands and the next PC, including the caller address
  loaded by RET. `CheckedTrace.frame` preserves every non-writable byte.
  [CheckedBlock](X86/CheckedBlock.lean) proves `returns_block` for
  ordinary and permission-checked returns from the same block decode.
  `checked_arrives_block` checks the same operands and canonical target
  addresses on paths that stop at an intermediate state.
  `arrivesWith_block` shares the proof of an intermediate path
  between the functional and permission-checked modes.
* [Finality](X86/Finality.lean) proves in `returns_isLockTimeSatisfied`
  that the fork's linked x86-64 helper returns the Lean verdict in RAX,
  pops the original caller address and writes only the spill at RSP+40.
  `checked_isLockTimeSatisfied` also checks permission for each of these
  accesses. [InputAccess.after](InputAccess.lean) proves that the spill
  leaves every pointer to a readable sequence field intact.

Why it matters: A proof over a disassembler's listing would have to trust
every instruction length and jump target. Here Lean computes both from
the pinned bytes. A second proof connects the x86-64 btcd return value
to the same Lean rule used on RV64. The checked model assumes ordinary
user memory below 2⁴⁷, SSE enabled, and CET and alignment checking disabled.
The x86-64 Script helpers still assume successful accesses.

## Bitcoin Core finality on both architectures

Core accepts a zero lock time immediately. When a nonzero lock time
equals the cutoff, every sequence must be final.

Checked claims:

* [CoreHeap](CoreHeap.lean) proves in `Inputs.next` that a live cursor
  reads the next sequence at offset 72 and advances 104 bytes. The end
  pointer matches exactly at exhaustion. `Heap.after` preserves all
  these fields across writes to a disjoint stack frame.
* [RV64](RV64/CoreFinality.lean) proves in `returns_isFinalTx` that
  the relocated symbol returns `TxBody.isLockTimeSatisfied` in a0,
  restores SP and the link and writes just the link and guard copy.
* [x86-64](X86/CoreFinality.lean) proves in `returns_isFinalTx` that
  the relocated symbol returns the same verdict in RAX, pops the
  original return address and writes just the guard copy.
* Both modules prove `checked_isFinalTx` with explicit permissions for
  the text, guard, stack and transaction. [TransactionAccess.after](CoreAccess.lean)
  shows that the vector still points at readable sequence fields after
  the stack stores. The loop consumes those permissions one field at a time.

Why it matters: These proofs connect both Core builds to the same
absolute lock-time rule as btcd. Each derives the successful guard
comparison from the entry layout. Neither needs a runtime contract.
The caller supplies the loaded bytes and memory permissions at entry.

## Spend entry points

[SpendImages](SpendImages.lean) contains the pinned entry bytes for
both btcd and Core, plus the first 24 bytes of the Go allocation
descriptors for the engine, script pair, stack items and bytes.
[SignatureImages](SignatureImages.lean) binds the signature and public
key checks, parsing helpers, base verifier constructor and verification
methods on both btcd targets to the pinned executable segments.
It includes the parse error data and the linked `errors.As` code and
type descriptors used by the CHECKSIG caller.

[StackImages](StackImages.lean) binds both btcd DupN and OP_HASH160
handlers, the digest allocation descriptors, the Hash160 and
RIPEMD-160 wrappers, and both SHA-256 entry points.

[WitnessImages](WitnessImages.lean) binds the linked btcd constructor
helper and both witness program recognizers for each architecture.
The [empty-script rule](Spend/Empty.lean) gives
the specification result for the first btcd constructor rejection.

Checked claims:

* `verifyScript_empty` gives `evalFalse` for two empty scripts with
  any consensus flags and any witness.
* `scriptCheck_empty` gives the per-input verdict when the ordered coins
  have the transaction's input count and both selected scripts are empty.
* [Entry](Spend/Entry.lean) relates the argument index to the input
  slice and the selected script header. The signed checks succeed
  for every valid represented index. The spills preserve those reads.
* [Entry.WitnessFields](Spend/WitnessFields.lean) keeps the input
  count, pointer array, selected pointer and witness length live
  across allocation on both Go targets.
* [RV64.NewEngine.selectInput](RV64/NewEngine.lean) proves that the
  constructor saves the caller arguments and selected script header
  for an arbitrary represented length. If either length is nonzero,
  `requestEngine` follows the call and trampoline to the allocator.
  `Request.size` reads 440 from the mapped type descriptor.
* [RV64.NewEngine.clearEngine](RV64/EngineClear.lean) checks all six
  loop iterations and the final 56 bytes. It proves that the constructor
  clears exactly 440 bytes and preserves SP and the goroutine register.
* [RV64.NewEngine.install](RV64/EngineFields.lean) checks the disabled
  barrier case and installs the flags, both cache pointers and amount.
  `fields_flags` proves the next flag read and `Spills.afterEngine`
  preserves the caller arguments across separated engine stores.
* [RV64.NewEngine.requestPair](RV64/EnginePair.lean) checks both
  P2SH settings when the locking script length differs from 23 and
  CLEANSTACK and SIGPUSHONLY are off. The two slice headers need
  48 bytes according to the mapped descriptor.
* [RV64.NewEngine.Request.call](RV64/EngineObject.lean) checks the
  first allocator entry and type descriptor. `Spills.afterCall`
  preserves the saved arguments without constraining outgoing slots.
* [RV64.NewEngine.requestScripts](RV64/EngineSetup.lean) composes
  the linked input selection, first allocation, clearing and field
  stores through the second request. It leaves the engine and
  both original script headers available to the next call.
* [RV64.NewEngine.installHeaders](RV64/EngineHeaders.lean) reaches the
  parser loop at index zero. `writtenHeaders` reads back both original
  Go slice headers and the local array pointer.
* [RV64.NewEngine.Initialized.afterHeaders](RV64/EngineLive.lean)
  proves that the new array and the local pointer update preserve
  all initialized engine bytes. `Spills.afterHeaders` preserves the
  original arguments and link.
* [RV64.NewEngine.enterLoop](RV64/EngineLoop.lean) checks the linked
  constructor from entry to the first parser loop test. It composes
  both allocation responses with all stores and the barrier tests.
* [RV64.NewEngine.enterParser](RV64/EngineParse.lean) checks the
  linked call to `checkScriptParses` on the selected unlocking script.
  `requestParse` handles either index up to the 10000-byte size limit.
* [RV64.Parse.firstNext](RV64/ParseEntry.lean) follows the linked
  version-zero parser through the stack check, initialization and
  eleven-word copy. `receiver` proves that the actual argument to
  `Next` is fresh, and `links` preserves both saved return addresses.
* [RV64.Next.checked_stopped](RV64/NextAccess.lean) checks return
  on prior error or exhaustion. `checked_of_lookup` requires a writable
  ordinal only on the live branch.
* [RV64.Parse.returns_empty](RV64/ParseEmpty.lean) proves that the
  linked version-zero parser returns a nil error on an empty script
  after calling `Next`. The caller's saved link and disjoint reads
  survive the nested call.
* [RV64.Next.checked_one](RV64/NextOneAccess.lean) checks a complete
  width-one token return at any in-range index with the write barrier
  disabled. The result includes the exact heap and token relation.
* [RV64.Parse.consume](RV64/ParseIteration.lean) advances the parser
  by one width-one token. The linked loop reenters `Next` with a nil
  error, the same receiver and the updated cursor.
* [RV64.Parse.returns_widthOne](RV64/ParseWidthOne.lean) proves that
  version-zero parsing of a sequence of width-one opcodes returns
  a nil error. The remaining length bounds the loop. It covers the
  constant scripts via `WidthOne.constant`.
* [RV64.Next.checked_of_read](RV64/NextSuccessAccess.lean) checks
  the successful token return for every width, including direct pushes
  and PUSHDATA1, PUSHDATA2 and PUSHDATA4, with the barrier off.
* [RV64.Parse.returns_complete](RV64/ParseComplete.lean) checks the
  linked parser through return for every represented version-zero
  script whose tokens consume the entire byte list. The parser returns
  a nil error and keeps the saved link and reads outside the 248-byte
  parser area and nested link slot.
* [RV64.Parse.returns_malformed](RV64/ParseRejected.lean) follows
  the valid prefix to a failed read, checks the calls that build
  the error, then returns its non-nil interface and payload.
* [RV64.NewEngine.advanceParse](RV64/EngineAdvance.lean) checks the
  nil-error branch and advances the saved array cursor by one header.
  `exitParse` leaves the loop at index two. `AfterParse` records which
  stack slots and separated objects survive the call.
* [RV64.NewEngine.Parsing.step](RV64/EngineParsing.lean) combines
  the size check, parser call, nil return and loop continuation.
  The script and all opcode records come from the caller's memory.
* [RV64.NewEngine.parseScripts](RV64/EngineParsed.lean) reaches the script
  assignment from constructor entry. Both scripts may contain any sequence
  of width-one opcodes up to 10,000 bytes under the stated entry conditions.
  Both headers survive the two calls.
* [RV64.NewEngine.assign](RV64/EngineAssign.lean) installs the parsed
  array and advances the initial script index from zero to one exactly
  when the selected unlocking script is empty.
* [RV64.NewEngine.requestMain and requestAlt](RV64/EngineStackCall.lean)
  check both calls through the linked trampoline. The descriptor
  supplies a 24-byte element size for capacities 1003 and 1000.
* [RV64.NewEngine.installMain and installAlt](RV64/EngineStackStores.lean)
  place each returned pointer into its empty stack header. The second
  store sequence leads to tokenizer setup when WITNESS is off.
* [RV64.NewEngine.FrameData](RV64/EngineBytes.lean) tracks the 440 engine
  bytes, both script headers, pointers and saved arguments across calls
  preserving the live objects.
* [RV64.NewEngine.AtAlt.toTokenizer](RV64/EngineStackInit.lean) finishes
  installing both stack headers and reaches tokenizer setup with WITNESS
  off. Each pointer comes from a separate runtime response.
* [RV64.NewEngine.initStacks](RV64/EngineStacks.lean) reaches tokenizer
  setup from entry through both parsers and all four allocations for
  bounded width-one scripts under the stated flag and memory conditions.
* [RV64.NewEngine.AtTokenizer.select](RV64/EngineSelect.lean) checks
  both script indices and loads the selected slice. The following blocks
  clear the 88-byte tokenizer and set its slice and opcode ordinal.
* [RV64.NewEngine.AtTokenizer.initialize](RV64/EngineTokenizer.lean)
  reaches the transaction copy. The installed tokenizer has the selected
  slice, cursor zero, ordinal minus one and a nil error.
* [RV64.NewEngine.copyTransaction](RV64/EngineTransaction.lean) checks
  the eight words copied from the live transaction. The final model
  carries the input index, a fresh tokenizer and a nil witness program.
* [RV64.NewEngine.Ready.finish](RV64/EngineSuccess.lean) proves a
  nonnil engine and a nil error at the linked return. The original PC,
  stack pointer and goroutine are restored.
* [RV64.NewEngine.returns_widthOne](RV64/EngineWidthOne.lean) proves
  the linked constructor returns a nonnil engine and nil error from
  entry for a nonempty pair of bounded width-one scripts under the
  stated restrictions. The OP_0 proof below uses this engine.
* [RV64.NewEngine.returns_complete](RV64/EngineParseComplete.lean)
  extends the successful constructor return to two bounded scripts
  that parse completely, including pushes. It keeps the same four
  runtime allocations and checks both slice capacities.
* [Spend.parses_of_isPushOnly](Spend/PushOnly.lean) proves every
  push-only unlocking script parses completely. The opcode test
  skips the entire payload of each push.
* [RV64.PushOnly.returns_complete](RV64/PushOnly.lean) checks the
  linked push-only predicate for complete scripts. It tests the
  opcode after each successful read, skips payloads and returns
  true on exhaustion with a nil error. A true independent result
  suffices for [returns_pushOnly](RV64/PushOnly.lean).
  [returns_all](RV64/PushOnlyFailed.lean) covers a non-push before
  an arbitrary suffix and the two runtime calls on a failed read.
  Both exits retain the caller's saved link.
* [RV64.NewEngine.hashPointer](RV64/EngineHash.lean) tests a
  23-byte candidate against the independent P2SH rule. For complete
  scripts, [returns_unlessHash](RV64/EngineParseComplete.lean)
  permits that length when P2SH is off or the template fails.
* [RV64.NewEngine.returns_unexpected](RV64/EngineUnexpected.lean)
  checks a nil engine and error 63 from constructor entry when
  WITNESS and BIP16 are on and the selected input supplies a
  witness outside both templates.
* [RV64.NewEngine.returns_witnessAbsent](RV64/EngineWitnessAbsent.lean)
  checks the same path with an empty witness through the helper,
  tokenizer setup and transaction copy to a successful return.
* [RV64.BuildWitness.run](RV64/BuildWitness.lean) checks the
  unexpected-witness error from the linked constructor helper.
  The conversion copies the error and preserves both return links.
* [RV64.NewEngine.requestScriptsHash](RV64/EnginePushPair.lean)
  checks the enabled P2SH match, calls the linked push-only helper,
  marks the engine and reaches the 48-byte pair
  allocation request. The incoming link survives the scan.
  [parseScriptsHash](RV64/EnginePushParsed.lean) follows both parser
  calls and shows the P2SH marker is still one at loop exit.
  [returns_hash](RV64/EnginePushComplete.lean) follows the stack
  allocations and returns the marked engine with a nil error.
  [returns_notPushOnly](RV64/EnginePushRejected.lean) checks the
  early constructor rejection and relates it to the spend verdict.
* [RV64.NewEngine.returns_malformed_sig and returns_malformed_pk](RV64/EngineParseRejected.lean)
  prove constructor rejection agrees with
  [scriptCheck](Spend/ParseFailure.lean) for either malformed script
  under the stated entry, flag and runtime conditions. The nil engine
  and boxed error are observed at return before Execute.
* [RV64.Execute.toStep](RV64/ExecuteEntry.lean) invokes the linked
  public method on the returned receiver. The ordinary loop saves the
  two links and receiver, then calls Step.
* [RV64.Execute.AtStep.toNext](RV64/ExecuteStep.lean) uses the returned
  script count and index to prove the first Step call reaches Next on
  the engine's embedded tokenizer.
* [RV64.Execute.region](RV64/ExecuteFrame.lean) derives the execution
  frame permissions and the nested link's location from the constructor
  and parser frames when the caller reuses the same stack pointer.
* [RV64.Execute.firstNext](RV64/ExecuteInvoke.lean) connects the
  successful constructor return to the linked Execute, execution loop,
  Step and the first tokenizer call.
* [RV64.Execute.readFirst](RV64/ExecuteReadFirst.lean) checks
  the first call to executeOpcode after a successful constructor.
  [readStep](RV64/ExecuteReadStep.lean) accepts an arbitrary live
  byte offset with a complete suffix and separate opcode and
  operation counters. The call passes the [exact data slice](TokenSlice.lean).
* With WITNESS and P2SH enabled,
  [RV64.Execute.returns_payloadAbsent](RV64/ExecutePayloadAbsent.lean)
  runs the push for an empty selected witness.
  [RV64.Execute.returns_payloadUnexpected](RV64/ExecutePayloadUnexpected.lean)
  returns constructor error 63 for a nonempty witness.
* [RV64.Execute.returns_pushSequenceAbsent](RV64/ExecutePushAbsent.lean)
  returns the last item's truth with WITNESS and P2SH enabled.
  [RV64.Execute.returns_pushSequenceUnexpected](RV64/ExecutePushUnexpected.lean)
  rejects a nonempty selected witness in the constructor.
* [RV64.Execute.returns_pushLimitAbsent](RV64/ExecutePushLimitWitness.lean)
  checks the first excess push with an empty selected witness.
  `returns_pushLimitUnexpected` proves constructor rejection
  for a nonempty witness before Execute can run.
* [RV64.Execute.returns_pushSequenceOverLimit](RV64/ExecutePushOverLimit.lean)
  returns stack size error 16 after push 1,001. The independent
  [Script result](Spend/PushSequenceOverLimit.lean) rejects at the same depth.
* [RV64.EngineWitness.Split.agrees](RV64/EngineWitnessSplit.lean)
  supplies the [constructor fields](RV64/EngineWitnessSplitMemory.lean)
  and [parser inputs](RV64/EngineWitnessSplitSetup.lean) for one
  nonempty push in each script. The same responder handles all four
  allocations, both DropN conversions and the error on a false top.
* [RV64.Execute.returns_splitPush](RV64/ExecuteSplitSpend.lean)
  checks the constructor and both Steps with one push per script.
  The final status follows the truth of the locking payload.
* [RV64.Execute.dupOne](RV64/ExecuteDupOne.lean) checks the linked
  DupN(1) call with the write barrier off and a spare slot. The new
  header has the same pointer, length and capacity as the old top.
* [RV64.Execute.PushReady.dup](RV64/ExecuteDupStep.lean) reads OP_DUP,
  charges one operation and returns to Step+214 with all prior slots
  intact. The top can come from another script. Starting at depth 1
  through 1,000 leaves the new depth check to Step.
* [RV64.Execute.returns_dup](RV64/ExecuteDupSpend.lean) checks the
  constructor and Execute for one nonempty scriptSig push and a
  locking OP_DUP. PopBool reads the duplicate and leaves depth one.
* [RV64.Execute.smallMemEqual](RV64/ExecuteMemEqual.lean)
  compares one to 31 bytes at distinct addresses. The checked
  return reports equality exactly when every pair matches.
* [RV64.KeyHash.FindMarked.resume](RV64/EngineWitnessFindResume.lean)
  checks the RV64 opcode reader at all five valid starts in a
  standard key-hash script and the exhausted cursor at 25.
* [RV64.KeyHash.FindTesting.advance](RV64/EngineWitnessFindAdvance.lean)
  checks the RV64 deletion test at all token boundaries and
  resumes the opcode reader after the last comparison.
* [RV64.KeyHash.FindAt.scan](RV64/EngineWitnessFindScan.lean)
  carries the RV64 scan from its initial cursor through the terminal
  test with the exact retained bytes and change bit.
* [RV64.Execute.memEqual](RV64/ExecuteMemEqual.lean)
  checks the linked RV64 runtime's twenty-byte comparison. Five
  groups suffice even for unaligned inputs, with an early return
  on the first mismatching group.
* [Spend.KeyHashFixture.rvReject_of_weight](Spend/KeyHashRejectRV64.lean)
  links the RV64 Execute rejection to the selected transaction and
  spent output under zero flags. A key-hash mismatch fails the
  [independent evaluator](Spend/KeyHashReject.lean) at OP_EQUALVERIFY.
* [RV64.EngineWitness.KeyHash.baseVerifierIn](RV64/EngineWitnessBaseVerifier.lean)
  checks the same caller in any memory retaining the installed scripts,
  fields, linked code and data. The original caller supplies the zero-filled
  instance of this layout.
* [CloneAt.beginInputs](RV64/EngineWitnessCloneInput.lean) starts the RV64
  copy loop at index zero given the four type sizes in caller memory.
  [CloneInput.publish](RV64/EngineWitnessClonePublish.lean) extends the
  ordered prefix from a complete row copy and pointer store.
  [CloneInput.finish](RV64/EngineWitnessClonePublish.lean) separately
  proves that an exhausted input prefix survives the output allocation.
* [RV64.Execute.writerAnswer](RV64/ExecuteSigningTableAnswer.lean)
  checks the loaded writer method and both argument spills under the
  no-update assertion model. [RV64.Execute.enterEncoder](RV64/ExecuteSigningEncodeEntry.lean)
  separately follows the captured body to the base encoder at protocol zero.
* [RV64.Execute.driverRequest](RV64/ExecuteSigningRequest.lean)
  checks the RV64 driver's aligned LR.D.AQ, empty writer cache and
  type assertion call. The callback block starts from its return site.
* [LegacyHashExample.signedSingle_publicRV64](Spend/LegacySignedPublicRV64.lean)
  and [LegacyHashExample.invalidSingle_publicRV64](Spend/LegacyInvalidPublicRV64.lean)
  exhibit a checked public acceptance and rejection on the same
  missing-output method and key commitment. Both signatures parse.
* [KeyHashFixture.rvLegacyExecute_of_weight](Spend/KeyHashLegacyExecuteRV64.lean)
  proves the public RV64 Execute nil test equals the independent
  Script verdict for the missing-output SINGLE case with a matching
  commitment and two successfully parsed operands. Both outcomes
  leave the main stack empty.
* [KeyHashFixture.rvLegacyPlaced_of_weight](Spend/KeyHashLegacyPlacedRV64.lean)
  follows both RV64 CHECKSIG results through the actual stack stores
  and checked returns. The sole item at Step encodes the Script
  verdict for the selected missing-output SINGLE input.
* [KeyHashFixture.rvLegacyVerdict_of_weight](Spend/KeyHashLegacyVerdictRV64.lean)
  follows the scoped ECDSA response through four RV64 returns.
  CHECKSIG regains the original caller and receives the independent
  Script result in x10.
* [KeyHashFixture.rvLegacyCrypto_of_weight](Spend/KeyHashLegacyCryptoRV64.lean)
  follows the exceptional digest and the original verifier through
  the nil-cache branch to the RV64 ECDSA verification primitive.
  Its three measured operands give the independent Script verdict.
  `VerifierDigest.present` also takes a general returned digest
  tied to the saved signing caller and its protected reads.
* [WriterSupport.after](RV64/EngineWitnessSigningWriterSupport.lean)
  retains the original RV64 caller words and allocation images
  through stack, scratch and SHA updates.
* [KeyHashFixture.rvOrdinaryPublic_of_weight](Spend/KeyHashOrdinaryPublicRV64.lean)
  follows a matching RV64 key and two successful parses through
  ordinary signing, verification and the public return. It covers
  every admitted stack response and gives an explicit witness.
* [LegacyHashExample.signedAll_publicRV64](Spend/LegacyHashAllRV64.lean)
  returns nil after checking the signed ALL transaction.
  The companion with a changed second scalar returns error ten.
  Both restore the same caller at depth zero.
* [KeyHashFixture.rvLegacySigner_of_weight](Spend/KeyHashLegacySignerRV64.lean)
  checks the final RV64 signing digest copy and return to
  the base verifier.
* [KeyHashFixture.rvLegacyDriver_of_weight](Spend/KeyHashLegacyDriverRV64.lean)
  follows the two measured RV64 digest transfers and driver return
  to the signer's actual SP+8 slot. All verifier reads above the
  signing arguments and below the result buffer survive.
* [KeyHashFixture.rvLegacySecond_of_weight](Spend/KeyHashLegacySecondRV64.lean)
  reads the independent ordinary digest from the RV64 driver's
  stack after the measured second SHA call.
* [KeyHashFixture.rvLegacySum_of_weight](Spend/KeyHashLegacySumRV64.lean)
  follows the RV64 first digest from the accumulated SHA receiver
  into the one-shot SHA call through the actual returned slice.
* [KeyHashFixture.rvLegacyMessage_of_weight](Spend/KeyHashLegacyMessageRV64.lean)
  returns to the RV64 double-hash driver with the entire legacy message.
  The recorded stream gives the independent digest under mathematical finalization.
* [KeyHashFixture.rvLegacyTagWriter_of_weight](Spend/KeyHashLegacyTagWriterRV64.lean)
  checks all four RV64 signing method stores and both byte-order returns.
  The linked SHA call receives the measured bytes and earlier body stream.
* [KeyHashFixture.rvLegacyTagMethod_of_weight](Spend/KeyHashLegacyTagMethodRV64.lean)
  follows the RV64 fast encoder through the actual little-endian PutUint32 call.
  Its value word, slice and saved links come from the measured callback.
* [KeyHashFixture.rvLegacyTagBuffer_of_weight](Spend/KeyHashLegacyTagBufferRV64.lean)
  checks the actual UInt32 size and four-byte allocation request on RV64.
  The scoped allocator supplies the method buffer at the checked return link.
* [KeyHashFixture.rvLegacyTagCall_of_weight](Spend/KeyHashLegacyTagCallRV64.lean)
  reaches the RV64 binary writer with the original writer and signing method.
  The callee sees the four method bytes beside the completed transaction stream.
* [KeyHashFixture.rvLegacyReleased_of_weight](Spend/KeyHashLegacyReleasedRV64.lean)
  follows the scoped private-channel send through both RV64 returns.
  The callback retains the whole signing body and original signing method.
* [KeyHashFixture.rvLegacyDefer_of_weight](Spend/KeyHashLegacyDeferRV64.lean)
  reaches the RV64 nonblocking send with the actual buffer
  and channel, preserving both nil results and the encoded body.
* [KeyHashFixture.rvLegacyBodyWritten_of_weight](Spend/KeyHashLegacyBodyWrittenRV64.lean)
  returns the RV64 body encoder to its caller. The measured
  SHA stream agrees with the edited transaction codec.
* [KeyHashFixture.rvLegacyOutputsWritten_of_weight](Spend/KeyHashLegacyOutputsWrittenRV64.lean)
  checks the entire RV64 output loop. The SHA receiver
  holds the version followed by both counted signing vectors.
* [KeyHashFixture.rvLegacyOutputLength_of_weight](Spend/KeyHashLegacyOutputLengthRV64.lean)
  sends the measured script length of the same output
  immediately after its amount on RV64.
* [KeyHashFixture.rvLegacyOutputAmount_of_weight](Spend/KeyHashLegacyOutputAmountRV64.lean)
  checks the eight bytes of the first RV64 output amount
  and their SHA update, retaining the empty-vector exit.
* [KeyHashFixture.rvLegacyOutputWriter_of_weight](Spend/KeyHashLegacyOutputWriterRV64.lean)
  checks the actual output count before the first row read.
  The empty case reaches the witness test. The active case
  exposes the amount and script presented to the output writer.
* [KeyHashFixture.rvLegacyOutputCount_of_weight](Spend/KeyHashLegacyOutputCountRV64.lean)
  sends the measured output count after all effective inputs.
  The three CompactSize arms use the original SHA receiver.
* [KeyHashFixture.rvLegacyInputsWritten_of_weight](Spend/KeyHashLegacyInputsWrittenRV64.lean)
  follows the RV64 loop through every effective signing input.
  At the output branch, SHA holds the version and full counted input vector.
* [KeyHashFixture.rvLegacyInputWritten_of_weight](Spend/KeyHashLegacyInputWrittenRV64.lean)
  returns from the first effective input with the previous hash,
  output index, counted script and sequence in the SHA receiver.
* [KeyHashFixture.rvLegacyScriptLength_of_weight](Spend/KeyHashLegacyScriptLengthRV64.lean)
  follows the same effective row into the counted-byte helper,
  through the CompactSize write and back to its payload test.
* [KeyHashFixture.rvLegacyOutpoint_of_weight](Spend/KeyHashLegacyOutpointRV64.lean)
  checks the index load, four scratch stores and writer call that
  finish the first outpoint before the input script.
* [KeyHashFixture.rvLegacyInputHash_of_weight](Spend/KeyHashLegacyInputHashRV64.lean)
  appends the first previous transaction ID directly from its copied
  row and reaches the outpoint writer's nil return test.
* [KeyHashFixture.rvLegacyInputWriter_of_weight](Spend/KeyHashLegacyInputWriterRV64.lean)
  reaches the first input writer with the original outpoint and
  edited script, including the selected row under ANYONECANPAY.
* [KeyHashFixture.rvLegacyCountWritten_of_weight](Spend/KeyHashLegacyCountWrittenRV64.lean)
  writes the CompactSize length of the edited input list after
  the version, then checks the nil return to the serializer.
* [KeyHashFixture.rvLegacyInputCount_of_weight](Spend/KeyHashLegacyInputCountRV64.lean)
  follows the nil version-write return into the CompactSize call,
  using the input count in the edited transaction.
* [KeyHashFixture.rvLegacyVersionWritten_of_weight](Spend/KeyHashLegacyVersionWrittenRV64.lean)
  returns to the transaction encoder after the first modeled SHA
  write. Its two counters agree with the four version bytes read
  from the actual scratch buffer.
* [KeyHashFixture.rvLegacyVersion_of_weight](Spend/KeyHashLegacyVersionRV64.lean)
  reaches the first RV64 SHA writer with the selected transaction's
  version in wire order, the original scratch capacity and the
  initialized digest receiver.
* [KeyHashFixture.rvLegacyBody_of_weight](Spend/KeyHashLegacyBodyRV64.lean)
  reaches the RV64 transaction-body method with all eight
  arguments and the measured release closure. The edited
  transaction and saved method still give the legacy preimage.
* [KeyHashFixture.rvLegacyScratch_of_weight](Spend/KeyHashLegacyScratchRV64.lean)
  resumes the RV64 encoder with eight zero bytes after a
  private empty receive and a checked byte allocation request.
* [KeyHashFixture.rvLegacyReceive_of_weight](Spend/KeyHashLegacyReceiveRV64.lean)
  reaches the linked RV64 nonblocking receive with all three
  destination words zero and the actual initialized channel.
* [KeyHashFixture.rvLegacyPool_of_weight](Spend/KeyHashLegacyPoolRV64.lean)
  retains the initialized RV64 pool handle, channel methods and
  existing SHA-256 entry and trampoline. Go initialization is assumed.
* [KeyHashFixture.rvLegacyEncoder_of_weight](Spend/KeyHashLegacyEncoderRV64.lean)
  follows the checked RV64 callback to the linked protocol-zero
  base encoder with the edited body and measured signing method.
* [KeyHashFixture.rvLegacyCallback_of_weight](Spend/KeyHashLegacyCallbackRV64.lean)
  reaches the linked RV64 serialization callback with the actual
  digest, writer method and independently encoded signing message.
* [KeyHashFixture.rvLegacyTable_of_weight](Spend/KeyHashLegacyTableRV64.lean)
  follows the actual RV64 cold probe from Reset and preserves the
  initial digest and links through the scoped writer table response.
* [KeyHashFixture.rvLegacyReset_of_weight](Spend/KeyHashLegacyResetRV64.lean)
  checks the RV64 driver's linked Reset call, the eight SHA-256
  initial words and zeroed tail through the +100 return.
* [KeyHashFixture.rvLegacyHashState_of_weight](Spend/KeyHashLegacyHashStateRV64.lean)
  checks the RV64 hash driver's caller-result clear and linked
  allocation of a fresh 120-byte SHA-256 digest.
* [KeyHashFixture.rvLegacyWriter_of_weight](Spend/KeyHashLegacyWriterRV64.lean)
  checks the direct RV64 call to DoubleHashRaw and recovers the
  transaction and hash method from its serialization closure.
* [KeyHashFixture.rvLegacyBuffer_of_weight](Spend/KeyHashLegacyBufferRV64.lean)
  proves the RV64 ordinary signing caller receives a fresh zero array
  and retains the measured preimage through that allocation.
* [KeyHashFixture.rvLegacyPreimage_of_weight](Spend/KeyHashLegacyPreimageRV64.lean)
  derives the ordinary legacy preimage and digest by applying the
  Lean codec to the edited RV64 transaction and its method word.
* [KeyHashFixture.rvLegacyInputSlice_of_weight](Spend/KeyHashLegacyInputSliceRV64.lean)
  checks the RV64 ANYONECANPAY decision and both unsigned bounds.
  Both edited slices reach the digest allocation path at +460.
* [KeyHashFixture.rvLegacySequences_of_weight](Spend/KeyHashLegacySequencesRV64.lean)
  checks both RV64 sequence loops. Only NONE and SINGLE clear
  the sequences of inputs other than the selected one.
* [KeyHashFixture.rvLegacyBlanked_of_weight](Spend/KeyHashLegacyBlankedRV64.lean)
  checks that RV64 SINGLE blanks exactly the copied outputs before
  the selected index, preserving every completed input script.
* [KeyHashFixture.rvLegacyMode_of_weight](Spend/KeyHashLegacyModeRV64.lean)
  connects the RV64 caller’s masked method to the legacy output
  count and the next loop for each ordinary branch.
* [KeyHashFixture.rvLegacyScripts_of_weight](Spend/KeyHashLegacyScriptsRV64.lean)
  checks the RV64 signing loop that installs the retained script in
  the selected input and clears the others without changing sequences
  or outputs.
* [KeyHashFixture.rvLegacyCopied_of_weight](Spend/KeyHashLegacyCopiedRV64.lean)
  checks the RV64 transaction copy through its return to the signing
  caller with both new arrays, the original records and the signing script.
* [KeyHashFixture.rvLegacyOutputs_of_weight](Spend/KeyHashLegacyOutputsRV64.lean)
  copies the original RV64 output records in order, preserves all
  inputs and reaches the common exit with the complete local header.
* [KeyHashFixture.rvLegacyInputs_of_weight](Spend/KeyHashLegacyInputsRV64.lean)
  copies all RV64 input rows in order, publishes their table entries
  and retains both arrays through the output allocation.
* [KeyHashFixture.rvLegacyTyped_of_weight](Spend/KeyHashLegacyTypedRV64.lean)
  reads both transaction descriptors and their pointer types from the
  RV64 fixture. Three typed allocations reach the first input test.
* [KeyHashFixture.rvLegacyClone_of_weight](Spend/KeyHashLegacyCloneRV64.lean)
  checks the RV64 transaction copy call, the original transaction
  and the first pointer-table allocation request. The saved input
  count agrees with both length arguments at makeslice.
* [KeyHashFixture.rvLegacyStripped_of_weight](Spend/KeyHashLegacyStrippedRV64.lean)
  checks each legacy separator-filter token on RV64 btcd and returns
  the unchanged slice, including any 0xab inside the pushed hash.
* [KeyHashFixture.rvLegacyStrip_of_weight](Spend/KeyHashLegacyStripRV64.lean)
  follows the ordinary RV64 signing branch to the first tokenizer
  call with the original four-byte or 25-byte script at offset zero.
* [KeyHashFixture.rvLegacySingle_of_weight](Spend/KeyHashLegacySingleRV64.lean)
  proves the RV64 btcd missing-output SINGLE digest at the actual
  return to the base verifier, for each fresh allocator stack choice.
* [KeyHashFixture.rvLegacyBranch_of_weight](Spend/KeyHashLegacyBranchRV64.lean)
  checks the RV64 signing mode against the last signature byte and the
  output count read from the selected transaction.
* [KeyHashFixture.rvLegacyHash_of_weight](Spend/KeyHashLegacyHashRV64.lean)
  checks the RV64 btcd call to calcSignatureHash with the selected
  transaction, input index, final signature byte and returned script code.
* [KeyHashFixture.rvLegacyRemoved_of_weight](Spend/KeyHashLegacyRemovedRV64.lean)
  returns the independent scriptCode and deletion bit through both
  RV64 helpers, preserving the selected caller and its links.
* [KeyHashFixture.rvLegacyScan_of_weight](Spend/KeyHashLegacyScanRV64.lean)
  reaches the first RV64 deletion cursor with the original script,
  complete pattern and a fresh 25-byte output allocation.
* [KeyHashFixture.rvLegacyFind_of_weight](Spend/KeyHashLegacyFindRV64.lean)
  follows the encoder through the checked length stores and actual
  return. The caller passes the full push and the original locking
  program to the deletion routine. The runtime services model a
  fresh allocation and a byte copy from the measured arguments.
* [KeyHashFixture.rvLegacyPattern_of_weight](Spend/KeyHashLegacyPatternRV64.lean)
  follows the complete signature into the push encoder. The allocator
  receives the mapped byte type, zero length and the exact capacity
  of the encoded signature.
* [KeyHashFixture.rvLegacyRemoval_of_weight](Spend/KeyHashLegacyRemovalRV64.lean)
  follows the embedded receiver into the RV64 removal helper. It reads
  both slices at that call, including the signature's final byte,
  and relates those arguments to the script code used for signing.
* [KeyHashFixture.rvLegacyBase_of_weight](Spend/KeyHashLegacyBaseRV64.lean)
  proves the RV64 btcd verifier reads tag one and calls the linked
  base method on the embedded receiver. Both outer links survive,
  and the selected signing digest still follows from the live memory.
* [KeyHashFixture.rvLegacyDigest_of_weight](Spend/KeyHashLegacyRV64.lean)
  proves the selected RV64 btcd signature method receives the legacy
  signing inputs when both parsers accept and the key hash matches.
  [Routed.legacy](RV64/EngineWitnessLegacyCall.lean) reads the four
  slices and transaction through x10. The Script verdict equals ECDSA
  verification over these inputs with clear flags.
* [KeyHashFixture.rvParseReject_of_weight](Spend/KeyHashFailedParseRV64.lean)
  proves RV64 btcd and Script both reject the selected two-push P2PKH
  spend with flags clear when the commitment matches but the public key
  or signature fails to parse. The final nil test reads x10 after
  Execute returns error 10, for every modeled scratch choice.
* [RV64.EngineWitness.KeyHash.verifierRejected_of_weight](RV64/EngineWitnessVerifierRejected.lean)
  proves that either parse failure reaches the public RV64 Execute
  return with ErrEvalFalse and no items left. The check uses the
  original engine and linked nil pop for the two-script input.
* [RV64.EngineWitness.KeyHash.verifierStored_of_weight](RV64/EngineWitnessVerifierStored.lean)
  proves the RV64 parse-error path writes a single empty stack item
  and returns to Step with the locking script fully consumed. Successful
  parsing reaches the signature verification method.
* [RV64.EngineWitness.KeyHash.verifierClassified_of_weight](RV64/EngineWitnessVerifierClassified.lean)
  follows a parse error through allocation, classification and the
  actual RV64 branch to a false CHECKSIG result. Successful parsing
  still stops at the linked verification call.
* [RV64.EngineWitness.KeyHash.verifierRouted_of_weight](RV64/EngineWitnessVerifierRouted.lean)
  reaches the linked verifier with the selected transaction, scripts
  and local receiver. Parse failure reaches a 24-byte allocator request
  with the original error and a distinct target type.
* [RV64.EngineWitness.KeyHash.verifierCopied_of_weight](RV64/EngineWitnessVerifierCopied.lean)
  checks both 288-byte copies in CHECKSIG. The real interface test
  selects the verifier or the parse error. The saved receiver still
  carries the selected transaction and its scripts.
* [RV64.EngineWitness.KeyHash.verifierConstructed_of_weight](RV64/EngineWitnessVerifierConstructed.lean)
  returns to the linked CHECKSIG caller. Success places the base tag
  and the complete verifier in its result. Failure returns the original
  error with a cleared object and rules out verification for every digest.
* [RV64.EngineWitness.KeyHash.verifierRecord_of_weight](RV64/EngineWitnessVerifierRecord.lean)
  follows both checked parser returns to the verifier constructor.
  Success carries all fourteen fields. Failure returns an empty record
  with both error words and excludes ECDSA verification for every digest.
* [RV64.EngineWitness.KeyHash.verifierSelected_of_weight](RV64/EngineWitnessVerifierSelected.lean)
  follows the actual error test in the enclosing parser. Success selects
  all 25 locking bytes and checks the reduced signature length against
  its original capacity. Failure keeps both linked error words.
* [RV64.EngineWitness.KeyHash.verifierReturned_of_weight](RV64/EngineWitnessVerifierReturned.lean)
  checks both RV64 parser error returns and the successful return.
  A non-nil interface excludes independent ECDSA verification for any
  digest. A nil interface carries the original hash type.
* [RV64.EngineWitness.KeyHash.verifierParsed_of_weight](RV64/EngineWitnessVerifierParsed.lean)
  tests the key parse result and reloads the signature prefix on success.
  The two modeled calls use the reached slice bytes and independent stack
  scratch. A failed key goes straight to the error block.
* [RV64.EngineWitness.KeyHash.verifierKey_of_weight](RV64/EngineWitnessVerifierKey.lean)
  follows both clear-flag encoding checks through their nil returns.
  The public-key parser receives the original key slice and the selected
  transaction remains installed in the receiver.
* [RV64.EngineWitness.KeyHash.verifierEncoding_of_weight](RV64/EngineWitnessVerifierEncoding.lean)
  separates the selected signature's final byte and passes the remaining
  bytes to the encoding checker with the same pointer and capacity.
* [RV64.EngineWitness.KeyHash.verifierParser_of_weight](RV64/EngineWitnessVerifierParser.lean)
  carries both selected payloads, the engine and the stripped transaction
  through two calls to the linked signature and key parser.
* [RV64.EngineWitness.KeyHash.verifierTransaction_of_weight](RV64/EngineWitnessVerifierReceiver.lean)
  locates the selected stripped transaction through x16 at the
  actual legacy constructor entry. Both script headers, input and
  script indices, nil caches and the zero separator are checked.
* [RV64.EngineWitness.KeyHash.verifierTransaction](RV64/EngineWitnessVerifierTransaction.lean)
  reaches the linked base verifier constructor with the selected
  key and signature. At this call all nine signature methods are
  executable and the original stripped transaction remains readable.
* [RV64.EngineWitness.KeyHash.baseVerifier](RV64/EngineWitnessBaseVerifier.lean)
  follows both clear loops and the call to `newBaseSigVerifier`.
  Both arguments refer to the selected scriptSig bytes, with the
  public key first and the signature second.
* [RV64.EngineWitness.KeyHash.checkSigPopped](RV64/EngineWitnessCheckSigPopped.lean)
  checks both linked stack pops. At opcodeCheckSig +94 the key
  header is saved, the signature is in registers and depth is zero.
* [RV64.EngineWitness.KeyHash.checkSigLoaded](RV64/EngineWitnessCheckSigLoaded.lean)
  carries the linked handler, stack helper and guard to the same
  CHECKSIG entry for a matching key digest.
* [RV64.EngineWitness.KeyHash.checkSigDispatch](RV64/EngineWitnessCheckSigDispatch.lean)
  checks the final Step through opcodeCheckSig entry with the
  signature and key still in their two original slots.
* [RV64.EngineWitness.KeyHash.equalFinished](RV64/EngineWitnessEqualFinished.lean)
  returns error 21 from Execute on a mismatch. A match calls Step
  at CHECKSIG with the original signature and public key.
* [RV64.EngineWitness.KeyHash.equalVerified](RV64/EngineWitnessEqualVerified.lean)
  follows both OP_EQUALVERIFY returns to dispatch. Mismatch carries
  the copied error 21 and all 21 bytes of the failure message.
* [RV64.EngineWitness.KeyHash.equalDecision](RV64/EngineWitnessEqualDecision.lean)
  checks PopBool and both OP_EQUALVERIFY branches. A match returns
  nil to dispatch. A mismatch reaches the string helper call.
* [RV64.EngineWitness.KeyHash.equalPlaced](RV64/EngineWitnessEqualPlaced.lean)
  checks the nil or one-byte result above both original unlocking
  items and the return to OP_EQUALVERIFY at +54.
* [RV64.EngineWitness.KeyHash.equalCompared](RV64/EngineWitnessEqualCompared.lean)
  checks both removals and the linked twenty-byte comparison.
  Its bit is one exactly when the key hash matches the commitment.
* [RV64.EngineWitness.KeyHash.equalLoaded](RV64/EngineWitnessEqualLoaded.lean)
  reaches the same EQUALVERIFY call with its handlers,
  comparison, type information and error strings mapped.
* [RV64.EngineWitness.KeyHash.equalDispatch](RV64/EngineWitnessEqualDispatch.lean)
  checks the next Step and reaches OP_EQUALVERIFY with all four
  items intact. The top two slices match precisely when the key
  hashes to the locking commitment.
* [RV64.EngineWitness.KeyHash.keyHashPushed](RV64/EngineWitnessKeyHashPushed.lean)
  checks the post-HASH160 stack limit and pushes the locking
  script's twenty bytes above the intact signature, key and digest.
* [RV64.EngineWitness.KeyHash.baseVerifierHolding](RV64/EngineWitnessLockedVerifier.lean)
  preserves the constructor's fixed fields through EQUALVERIFY and
  CHECKSIG on a matching key hash. Script index one is still active.
* [RV64.EngineWitness.KeyHash.hashStepHolding](RV64/EngineWitnessLockedHash.lean)
  keeps the constructor's transaction words, both script headers and the
  zero separator through the three hash replies and the return to Step.
* [RV64.EngineWitness.KeyHash.hashStep](RV64/EngineWitnessHashStep.lean)
  checks all three returns from the digest publication to Step,
  with the original signature and key below the twenty-byte result.
* [RV64.EngineWitness.KeyHash.hashPublished](RV64/EngineWitnessHashPublished.lean)
  checks all twenty copied bytes and four stores that publish
  the key hash above the original signature and public key.
* [RV64.EngineWitness.KeyHash.hashReturned](RV64/EngineWitnessHashResult.lean)
  checks all three twenty-byte copies and both returns from the hash
  wrappers. The opcode handler sees Lean HASH160 of the selected key
  in its stack result area.
* [RV64.EngineWitness.KeyHash.ripemdSumReply](RV64/EngineWitnessSumResult.lean)
  checks the linked call to Sum. Its modeled response contains
  RIPEMD-160 of the SHA-256 digest of the selected key.
* [RV64.EngineWitness.KeyHash.ripemdWriteReply](RV64/EngineWitnessWriteResult.lean)
  buffers the 32 bytes from the actual incoming slice using the
  modeled Write method. Both unlocking items and saved links survive.
* [RV64.EngineWitness.KeyHash.ripemdWriteEntry](RV64/EngineWitnessRipemdEntry.lean)
  checks the linked initialization of the RIPEMD-160 receiver.
  Write receives all five IV words, zero counts and the 32-byte
  SHA-256 digest of the selected public key.
* [RV64.EngineWitness.KeyHash.ripemd](RV64/EngineWitnessRipemd.lean)
  checks all four iterations of the digest copy. The linked RIPEMD-160
  wrapper receives the exact 32 bytes of the SHA-256 result on the
  selected key while both original unlocking items remain live.
* [RV64.EngineWitness.KeyHash.sha256Reply](RV64/EngineWitnessShaResult.lean)
  models the return of SHA-256 at its real entry. The actual
  slice determines all 32 bytes. Both original items survive
  arbitrary changes in the reserved lower stack.
* [RV64.EngineWitness.KeyHash.sha256](RV64/EngineWitnessShaEntry.lean)
  checks every byte clear in Hash160 and follows its trampoline
  to SHA-256 with the selected public key and both original slots.
* [RV64.EngineWitness.KeyHash.hash](RV64/EngineWitnessDigestEntry.lean)
  checks the newobject reply and the linked call to Hash160.
  The slice passed to the callee contains the original key bytes.
* [RV64.EngineWitness.KeyHash.request](RV64/EngineWitnessHashRequest.lean)
  pops the key duplicate and reaches runtime.newobject. The saved
  pointer and length still identify the selected key bytes.
* [RV64.EngineWitness.KeyHash.mapped](RV64/EngineWitnessHashMapped.lean)
  retains all 418 executable bytes of opcodeHash160 from the
  constructor entry to the reached call.
* [RV64.EngineWitness.KeyHash.dispatch](RV64/EngineWitnessKeyHashDispatch.lean)
  follows OP_HASH160 through the linked call. The two references to
  the key and the original lower slot survive the second charge.
* [RV64.EngineWitness.KeyHash.selectedBytes](RV64/EngineWitnessKeyHash.lean)
  loads two unlocking pushes and the selected coin's P2PKH script.
  The next Step after OP_DUP sees OP_HASH160, three stack entries
  and one charged operation. It has yet to execute the hash.
* [RV64.EngineWitness.Dup.agrees](RV64/EngineWitnessDup.lean)
  supplies this entry for any selected input among at most 2²¹.
  The [memory layout](RV64/EngineWitnessDupMemory.lean) adds the
  pinned DupN text to a separate copy of the split fixture.
* [RV64.Execute.executePairDupHolding](RV64/ExecuteSwitchPair.lean)
  retains the fixed engine fields, script headers and reset separator
  through the next locking Step when the DUP spills miss the headers.
* [RV64.Execute.executeSwitchSequence](RV64/ExecuteSwitchSequence.lean)
  carries 1 to 1,000 unlocking pushes to the first locking Step.
  [OP_DUP](RV64/ExecuteSwitchDup.lean) duplicates the final slice
  before the depth check. With [two pushes](RV64/ExecuteSwitchPair.lean)
  and more locking bytes, Step checks depth three and the loop calls
  it again at byte one. Both aliases still refer to scriptSig.
* [RV64.Execute.FirstPush.switch](RV64/ExecuteSwitch.lean)
  follows the first push through the script switch. Step starts
  script one at offset zero with the unlocking item still present.
* [RV64.Execute.returns_pushSequence](RV64/ExecutePushSpend.lean)
  follows a nonempty sequence of data pushes from NewEngine
  through the final pop, Boolean conversion and Execute return.
* [RV64.Execute.returns_payload](RV64/ExecutePayloadSpend.lean)
  returns scriptCheck through NewEngine and Execute for an empty
  unlocking script and one nonempty push with no unexpected witness.
  The saved caller links support both success and ErrEvalFalse.
* [RV64.Execute.FirstPush.observed](RV64/ExecutePayloadObserve.lean)
  checks Step and the final PopBool on an entire pushed slice.
  [The scan](RV64/ExecuteCastScan.lean) reads the original bytes
  and returns false for zero and negative zero.
* [RV64.Execute.PushAfter.condition](RV64/ExecutePushFinish.lean)
  checks the final stack depth, clears the empty alternate
  stack and enters CheckErrorCondition with the last push intact.
* [RV64.Execute.executePushSequence](RV64/ExecutePushSequence.lean)
  checks every dispatch in the first selected script when it
  consists of up to 1,000 nonempty pushes. All prior stack
  items retain their slices through the final opcode return.
* [RV64.Execute.FirstPush.secondPush](RV64/ExecuteSecondPush.lean)
  checks the nonterminal Step return and dispatches the next
  push. The first slice survives and the second starts at the
  cursor established by the actual first token.
* [RV64.Execute.newEngineFirstPush](RV64/ExecutePushEntry.lean)
  follows a successful constructor through the first data push
  in scriptSig or, if scriptSig is empty, in scriptPubKey.
* [RV64.Execute.ReadPath.push](RV64/ExecutePushPath.lean)
  follows a direct or length-prefixed push through both opcode
  returns. The stack gains the same slice and retains all prior
  items when it has spare capacity and the barrier is off.
* [Core.Ripemd.written](Core/RipemdWrite.lean) proves that the 32
  SHA-256 bytes remain pending in Core's RIPEMD-160 receiver.
  [Buffered.digest](Core/RipemdFinalize.lean) proves that the
  20-byte output matches RIPEMD-160 of those bytes.
* [Core.Memcmp.Response.zero](Core/Memcmp.lean) checks that the
  C result is zero exactly when the two represented ranges agree.
  A mismatch determines the sign from the first unequal byte.
* [Core.Sha.Initial.after](Core/ShaState.lean) preserves the eight
  initial SHA-256 words and the zero byte count across writes
  outside the 104-byte receiver.
* [DigestEqual.agrees](DigestEqual.lean) proves that the two
  20-byte operands agree byte for byte exactly when the public
  key hashes to the commitment in the locking script.
* [Ripemd.StateAt.words](RipemdState.lean) checks the five
  initial RIPEMD-160 words. [Ripemd.Initial.write and
  Ripemd.Buffered.digest](RipemdReply.lean) model the two methods
  on a 32-byte message read from memory.
* [ShaReply.digest](ShaReply.lean) reads the incoming slice
  from memory. Its modeled reply writes the 32 bytes of Lean's
  SHA-256 result and keeps every disjoint read unchanged.
* [Core.Legacy.HeaderAt.version_copy](Core/LegacyVersion.lean) identifies
  the first four bytes of the legacy signing preimage from the copied
  version field. [Core.Sha.Buffered.extend](Core/ShaExtend.lean)
  appends the next measured slice to the message in the SHA-256
  receiver and keeps reads outside its 104 bytes unchanged.
* [Core.Sha.written](Core/ShaWrite.lean) models one Write on
  an initialized SHA-256 receiver. It compresses the complete
  blocks and stores the pending bytes and total count.
  [Buffered.digest](Core/ShaFinalize.lean) recovers the digest
  of the original input using only that receiver.
* [DigestInfo.rv64 and DigestInfo.amd64](Digest.lean) read the
  pinned array and byte descriptors from memory. Both arrays have
  20 one-byte elements and no pointer fields.
* [Spend.keyParses_of_bad_shape](Spend/KeyShape.lean) proves that a key
  with the wrong length for its SEC1 tag cannot parse. Both Core targets
  can use this fact before computing a signature digest.
* [Spend.keyHashPatternAt](Spend/LegacyMatch.lean) proves that
  the guarded memory comparison can match only at offset two in
  the locking program, and only when the full signature equals
  the committed hash.
* [LegacyBuffer.move_append](LegacyBuffer.lean) proves that
  appending an incoming slice after a prefix gives their exact
  concatenation. The allocation and move models preserve all
  disjoint reads, including when the source and destination overlap.
* [VerifyMessage.made](VerifyMessage.lean) copies the incoming Go
  strings into fresh storage. Both binaries supply the same name
  and suffix for `OP_EQUALVERIFY failed`.
* [ScriptErrorInfo.rv64 and ScriptErrorInfo.amd64](ScriptErrorInfo.lean)
  read both Go interface tables. The pointer target is a 24-byte script
  error, and the parse error has a different concrete type.
* [SingleInfo.rv64 and SingleInfo.amd64](SingleInfo.lean) read
  the 32-byte array type for legacy SINGLE without a corresponding
  output. Each array points to the byte type from its own executable.
* [ShaTypeInfo](ShaTypeInfo.lean) checks the 120-byte digest and
  its pointer type. [WriterInfo](WriterInfo.lean) recovers the linked
  hash methods and writer assertion on each target. The
  [modeled writer table](WriterTable.lean) changes only its four words.
* [ShaStream.At.sum_read](ShaStreamSum.lean) reads back the finalized
  SHA-256 digest from the 32-byte result of an empty-prefix Sum call.
* [ShaStream.At.write](ShaStreamWrite.lean) extends the input represented
  by a [SHA-256 receiver](ShaStream.lean) using its real count and source
  bytes. [ShaStream.publish_frame](ShaStreamStore.lean) confines the model's
  writes to that receiver. `ShaStream.At.finish` gives the hash of the stream.
* [HashInitial.of_pairs](HashInitial.lean) recovers all eight
  SHA-256 initial words from the digest object's four packed reads.
* [SerializerCompact](SerializerCompact.lean) reads one-, three-
  and five-byte CompactSize fields in the writer's memory.
* [SerializerWord.read32](SerializerWord.lean) identifies the four
  input bytes of a writer call with an unsigned word's wire encoding.
* [SerializerChannel](SerializerChannel.lean) models the empty
  receive and the return of the measured eight-byte scratch slice.
* [TxTypeInfo](TxTypeInfo.lean) checks the input and output record sizes
  and both pointer types for the Go transaction copy. The element field
  of each pointer descriptor names the record type in that executable.
  The live table entries hold pointers to record instances.
* [TrueInfo.rv64 and TrueInfo.amd64](TrueInfo.lean) read the array
  descriptors for a true result. Both name a single byte and the
  matching executable's byte type.
* [StackPush.fields](StackPush.lean) describes the same four stores
  on both targets. The new item keeps the source pointer, length
  and capacity. The preceding headers stay unchanged.
* [RV64.Execute.ToNext.run](RV64/ExecuteNext.lean) checks the first
  tokenizer return for an empty unlocking script. Step reloads the live
  record and empty payload for the call to executeOpcode.
* [RV64.Execute.firstOpcode](RV64/ExecuteOpcode.lean) reaches the linked
  executeOpcode entry from the returned engine. The record pointer
  identifies the original first byte of the locking script.
* [RV64.Execute.smallOpcode](RV64/ExecuteChecks.lean) checks the linked
  tests for values through OP_16. With the stated context, payload and
  conditional stack the code calls dispatchOpcode.
* [RV64.Execute.dispatchContext](RV64/ExecuteContext.lean) derives
  the nil Taproot context, empty conditional stack and disabled minimal
  flag from the constructor and the first token's exact stores.
* [RV64.Execute.firstDispatch](RV64/ExecuteDispatch.lean) connects the
  linked public method to dispatchOpcode for an empty unlocking script.
  The locking script has 1 to 10,000 bytes, all opcodes have width one,
  and the first byte is at most `0x60` (OP_16).
* [RV64.Execute.selectZero](RV64/ExecuteZeroEntry.lean) follows the
  first zero byte to the inlined push. `skipGrowth` proves the empty
  stack has room for the element.
* [RV64.Execute.pushZero](RV64/ExecuteZeroPush.lean) proves the inlined
  append for OP_0. The main stack has depth one and holds a nil slice.
  The dispatcher returns a nil error that executeOpcode forwards.
* [RV64.Execute.dispatchZero](RV64/ExecuteZeroCall.lean) composes
  the linked dispatcher from entry through RET for a zero record.
  The saved register values and resulting memory are exact.
* [RV64.Execute.dispatchNil](RV64/ExecuteNilReturn.lean) follows
  the OP_0 dispatcher from its entry to the saved link. Given a nil
  data pointer, spare stack capacity and a disabled write barrier,
  [nilRoom and storeNil](RV64/ExecuteNilSlot.lean) check the capacity
  branch and the nil slice stores at the current depth.
* [RV64.Execute.afterZero_link](RV64/ExecuteZeroFrame.lean) locates
  the opcode link between the dispatcher spills. The push preserves
  that link and live reads outside the constructor frame.
* [RV64.Execute.firstZero](RV64/ExecuteZero.lean) follows Execute
  through the first OP_0 and both opcode returns. Step resumes with
  one nil slice and a nil error.
  [secondOpcode](RV64/ExecuteSecondToken.lean) follows the loop
  back to Step and reaches the dispatcher for the second byte.
  [returns_zeroNop](RV64/ExecuteNopSpend.lean) checks the OP_NOP
  branch and the final rejection for an empty unlocking script
  and OP_0 OP_NOP.
  [returns_zeroNops](RV64/ExecuteNops.lean) follows the same
  false-stack return after one through 201 OP_NOPs. Each Step
  advances the cursor and counts the operation.
* [RV64.Execute.singleDone](RV64/ExecuteLimit.lean) checks the stack
  bound, opcode index update and end-of-script tests leading to
  DropN on the empty alternate stack.
* [RV64.Execute.dropAfterZero](RV64/ExecuteDrop.lean) proves the
  call to DropN from public Execute on a returned engine with empty
  scriptSig and a single OP_0. The alternate stack is empty.
* [RV64.Execute.requestDrop](RV64/ExecuteDropBox.lean) checks that
  DropN with count zero sends error 28 to convT. The continuation
  returns the resulting data pointer and the linked error table.
* [RV64.Execute.DropRequest.finish](RV64/ExecuteDropRuntime.lean)
  proves the checked return from DropN under the existing copy
  contract. The error table and the three copied words are exact.
* [RV64.Execute.zeroDropped](RV64/ExecuteDropped.lean) follows
  the one-byte OP_0 case to the Step continuation after DropN.
  Exactly one convT call copies the ignored error.
* [RV64.Execute.resumeStep](RV64/ExecuteFinish.lean) checks the
  continuation after DropN. It ignores both result words and returns
  done with a nil error after the second plain script.
* [RV64.Execute.Dropped.saved](RV64/ExecuteSaved.lean) proves that
  all three return links and both saved receiver pointers survive
  the opcode calls and the alternate stack drop.
* [RV64.Execute.Dropped.zero](RV64/ExecutePostDrop.lean) recovers
  the one-element stack and plain script fields from the constructor,
  opcode stores and the conversion contract.
* [RV64.Execute.zeroCondition](RV64/ExecuteCondition.lean) checks
  the path from Execute through the Step return to CheckErrorCondition.
  The one-item stack still requires the final truth test.
* [RV64.Execute.cleanOne](RV64/ExecuteCheckEntry.lean) checks that
  either CLEANSTACK branch accepts a single stack item. The final
  condition check calls PopBool on the main stack.
* [RV64.Execute.nipOne](RV64/ExecuteNip.lean) checks that nipN at
  index zero and depth one returns the first slice, sets depth zero
  and returns a nil error.
* [RV64.Execute.popEmpty](RV64/ExecutePop.lean) proves that PopBool
  removes a sole zero-length slice and returns false with a nil error
  without reading any payload bytes.
* [RV64.Execute.toPop](RV64/ExecuteToPop.lean) connects the final
  condition entry to PopBool. The larger Step frame supplies a
  nonwrapping stack bound for both nested calls.
* [RV64.Execute.zeroObserved](RV64/ExecuteObserve.lean) follows
  the returned engine through a single OP_0 to the false Boolean
  and nil error from PopBool. The client has yet to box ErrEvalFalse.
* [RV64.Execute.requestFalse](RV64/ExecuteFalse.lean) checks the
  false branch and its error 10 boxing request. The condition,
  loop and wrapper each have a checked return.
* [RV64.Execute.rejectMemory_links](RV64/ExecuteFalseFrame.lean)
  locates the three saved return addresses after the final pop and
  error stores. The resulting stack depth is zero.
* [RV64.Execute.Observed.box](RV64/ExecuteFalseBox.lean) checks
  the final conversion request and proves that the copied value
  preserves error 10, the three saved links and the stack depth.
* [RV64.Execute.executeZero](RV64/ExecuteFalseReturn.lean) follows
  OP_0 from the public method entry through the final return. The
  caller gets the linked error table and a copy of ErrEvalFalse.
* [RV64.Execute.returns_zero](RV64/ExecuteZeroSpend.lean) connects
  the constructor and method returns to `scriptCheck` for the selected
  empty scriptSig and OP_0 locking script. The machine requires
  CLEANSTACK, SIGPUSHONLY, MINIMALDATA and WITNESS off.
* [RV64.Execute.selectPositive](RV64/ExecutePositiveEntry.lean)
  checks dispatch for OP_1 through OP_16. The linked call passes the
  main stack and the opcode minus 80. The dispatcher returns nil
  after PushInt.
* [RV64.Execute.requestNumber](RV64/ExecuteNumberEntry.lean) checks
  the PushInt call to the allocator trampoline. The saved number,
  receiver and link occupy the frame and its argument slots.
* [RV64.Execute.encodeNumber](RV64/ExecuteNumberBytes.lean) checks
  the single iteration that writes the number byte. `numberSlice`
  proves that both sign tests leave a one-byte result.
* [RV64.Execute.pushNumber](RV64/ExecuteNumberPush.lean) proves that
  the initial stack accepts the encoded item without growth. The
  depth becomes one and the header points to the new byte slice.
* [RV64.Execute.numberJump](RV64/ExecuteNumberCall.lean) checks
  the trampoline and the linked descriptor for the nine-byte
  allocation. The helper contract preserves the caller's saved words.
* [RV64.Execute.encodeFirst](RV64/ExecuteNumberEncode.lean) connects
  the fresh byte store to the append branch. It reloads the original
  main stack header and checks the capacity.
* [RV64.Execute.finishNumber](RV64/ExecuteNumberReturn.lean)
  checks the path from the allocator response to the dispatcher.
  `numbered_fields` reads the resulting byte through its slice header.
* [RV64.Execute.DispatchCall.positive](RV64/ExecutePositiveCall.lean)
  derives the PushInt call from the dispatcher's entry. The original
  engine and linked record supply both arguments.
* [RV64.Execute.AtNumber.request](RV64/ExecuteNumberStack.lean)
  proves the allocator request from the PushInt entry. The frame and
  argument stores preserve the live regions outside the constructor.
* [RV64.Execute.NumberLive.empty](RV64/ExecuteNumberLive.lean)
  proves the original stack header survives the runtime call.
  The allocator may use the outgoing argument area.
* [RV64.Execute.firstPushed](RV64/ExecuteNumberResult.lean)
  follows public Execute from a returned engine for a single OP_1
  through OP_16 to the dispatcher's continuation after PushInt.
  The checked trace includes one typed byte allocation.
* [RV64.Execute.Numbered.links](RV64/ExecutePositiveFrame.lean)
  derives the two nested caller links after PushInt. `Numbered.fields`
  recovers the depth, slice header and byte at that point.
* [RV64.Execute.firstPositive](RV64/ExecutePositive.lean) connects
  public Execute on a returned engine to Step after the first OP_1
  through OP_16. Both opcode calls have returned nil. The item header
  points to the encoded byte.
* [RV64.Execute.Numbered.saved](RV64/ExecutePositiveState.lean)
  proves all five caller slots survive the positive push. The script
  index, opcode index and two other stack depths retain their values.
* [RV64.Execute.AfterPositive.dropped](RV64/ExecutePositiveDrop.lean)
  checks the stack limit and script end, then proves the return from
  DropN after the same error conversion used for OP_0.
* [RV64.Execute.AfterPositive.data](RV64/ExecutePositiveData.lean)
  recovers the encoded item and all five saved words after the
  drop. The error conversion must preserve the new byte.
* [RV64.Execute.Dropped.positive](RV64/ExecutePositiveFinish.lean)
  checks that Step returns done and nil. The linked loop forwards
  the same engine and the final-script flag to CheckErrorCondition.
* [RV64.Execute.positiveCondition](RV64/ExecutePositiveCondition.lean)
  reaches the final check from the public call, with one allocation,
  one error conversion and the same byte on the main stack.
* [RV64.Execute.popPositive](RV64/ExecutePopPositive.lean)
  proves a one-byte item other than zero and negative zero pops
  as true. The final condition returns nil on that Boolean.
* [RV64.Execute.PositiveCondition.observe](RV64/ExecuteObservePositive.lean)
  checks that the live stack pop returns true when the item names
  the encoded number.
* [RV64.Execute.PoppedTrue.finish](RV64/ExecutePositiveReturn.lean)
  checks the condition, loop and wrapper returns. The caller gets
  a nil error interface and the main stack depth is zero.
* [RV64.Execute.returns_positive](RV64/ExecutePositiveSpend.lean)
  proves the linked constructor and Execute return the selected
  input's `scriptCheck` verdict for an empty scriptSig and a single
  OP_1 through OP_16. The four machine flags have the same restrictions
  as for OP_0. The specification requires witness checking off or an
  empty witness.
* [RV64.Execute.returns_numberSuffix](RV64/ExecuteNumberSuffix.lean)
  extends this acceptance proof through zero to 201 OP_NOPs. Each
  step preserves the live number until PopBool reads it.
* [RV64.Execute.returns_zeroOverLimit](RV64/ExecuteOverLimit.lean)
  proves that OP_0 followed by 202 OP_NOPs returns error 15 before
  the final truth check. The engine still holds one stack item.
  [returns_numberOverLimit](RV64/ExecuteNumberOverLimit.lean)
  checks the same failure for OP_1 through OP_16. The original
  number and its stack entry survive the count error.
* [X86.NewEngine.selectInput](X86/NewEngine.lean) checks the signed
  index, reads the scriptSig and saves both headers and the incoming
  arguments. For either script length nonzero, `requestEngine` reaches
  the first allocation. `Request.size` reads 440 from the type descriptor.
* [X86.NewEngine.clearEngine](X86/EngineClear.lean) checks six
  loop iterations and four trailing stores. They clear exactly 440
  bytes, even when the allocation starts with arbitrary contents.
* [X86.NewEngine.install](X86/EngineFields.lean) checks the disabled
  write barrier and installs the original flag word, cache pointers
  and input amount. `fields_framed` and `Spills.afterEngine` preserve
  disjoint reads and the constructor's saved arguments.
* [X86.NewEngine.requestPair](X86/EnginePair.lean) proves the two
  P2SH paths reach the same allocation when the locking script length
  differs from 23 and CLEANSTACK and SIGPUSHONLY are off.
  `PairRequest.size` reads the 48-byte allocation size from the descriptor.
* [X86.NewEngine.Request.call](X86/EngineObject.lean) checks the first
  allocator entry against the runtime contract. `Spills.afterCall`
  preserves the caller arguments across a response that keeps the
  upper 224 bytes of the frame.
* [X86.NewEngine.requestScripts](X86/EngineSetup.lean) connects the
  checked constructor entry through one successful allocation to the
  second request, with an initialized engine and all arguments saved.
* [X86.NewEngine.installHeaders](X86/EngineHeaders.lean) checks the
  writes after the second allocation. `writtenHeaders` proves the first
  slice describes the selected scriptSig and the second describes
  the caller's scriptPubKey.
* [X86.NewEngine.enterLoop](X86/EngineLoop.lean) checks the path from
  the entry through both allocations to the first parser loop test.
  [EngineLive](X86/EngineLive.lean) proves the second allocation and
  header stores preserve the engine, the saved registers and the arguments.
* [X86.NewEngine.enterParser](X86/EngineParse.lean) checks that the
  first call to checkScriptParses gets version zero and the selected
  scriptSig slice header when its length is at most 10,000 bytes.
* [X86.Parse.firstNext](X86/ParseEntry.lean) checks the version-zero
  parser from entry to the first Next call. `receiver` applies the
  shared [fresh_copied](RV64/ParseEntry.lean) proof after checking
  the overlapping vector stores and the pushed return link.
* [X86.Next.checked_stopped](X86/NextAccess.lean) checks the false
  return on exhaustion or an existing error. It requires no receiver
  writes. [X86.Parse.returns_empty](X86/ParseEmpty.lean) proves that
  the version-zero parser returns a nil error for an empty script.
* [X86.Next.checked_one](X86/NextOneAccess.lean) checks the live
  width lookup and the disabled-barrier return. [X86.Parse.consume](X86/ParseIteration.lean)
  advances by one and preserves the links and receiver address.
  [X86.Parse.returns_widthOne](X86/ParseWidthOne.lean) proves the
  parser returns nil for every represented sequence of width-one opcodes
  shorter than 2³¹ bytes under its stack and memory conditions.
* [X86.NewEngine.parseScripts](X86/EngineParsed.lean) checks both
  parser calls from constructor entry through the loop exit.
  [EngineParsing](X86/EngineParsing.lean) carries the original script
  bytes and opcode tables through the calls. [EngineAdvance](X86/EngineAdvance.lean)
  checks how the constructor reloads its loop variables and saved slots.
* [X86.NewEngine.assign](X86/EngineAssign.lean) checks the script array
  and first index. [EngineStackCall](X86/EngineStackCall.lean) checks
  the two allocation requests. [EngineStackStores](X86/EngineStackStores.lean)
  checks both returned stack headers and the WITNESS-off branch.
* [X86.NewEngine.initStacks](X86/EngineStacks.lean) reaches tokenizer
  setup from constructor entry. [EngineBytes](X86/EngineBytes.lean)
  and [EngineStackInit](X86/EngineStackInit.lean) track the engine,
  both script headers and the caller's saved slots across both calls.
* [EngineSelect](X86/EngineSelect.lean) checks the x86-64 conditional
  move and six vector stores. [AtTokenizer.initialize](X86/EngineTokenizer.lean)
  reaches the transaction copy with a fresh tokenizer for the chosen script.
* [EngineTransaction](X86/EngineTransaction.lean) and
  [EngineSuccess](X86/EngineSuccess.lean) check the x86-64 transaction
  copy and the return to the saved address. [returns_widthOne](X86/EngineWidthOne.lean)
  joins these blocks to constructor entry. The engine retains the input
  slice pointer, count and selected index, with a fresh tokenizer and
  two empty stacks for Execute.
* [X86.Next.checked_of_read](X86/NextSuccessAccess.lean) checks
  successful reads of all token widths. The
  [parser loop](X86/ParseComplete.lean) terminates when the tokens
  consume the entire script. [X86.NewEngine.returns_complete](X86/EngineParseComplete.lean)
  connects both parser calls to the constructor return under the
  stated bounds, flag restrictions and allocation contracts.
* [X86.PushOnly.returns_complete](X86/PushOnly.lean) checks the
  linked push-only predicate for complete scripts. It tests the
  opcode after each successful read, skips payloads and returns
  true on exhaustion with a nil error. A true independent result
  suffices for [returns_pushOnly](X86/PushOnly.lean).
  [returns_all](X86/PushOnly.lean) covers arbitrary represented bytes.
  [ViaFailure](X86/PushOnlyFailed.lean) ties a failed read to the
  live cursor and the two runtime calls.
* [X86.NewEngine.hashPointer](X86/EngineHash.lean) tests a
  23-byte candidate against the independent P2SH rule. For complete
  scripts, [returns_unlessHash](X86/EngineParseComplete.lean)
  permits that length when P2SH is off or the template fails.
* [X86.NewEngine.returns_unexpected](X86/EngineWitnessUnexpected.lean)
  checks a nil engine and error 63 from constructor entry when
  WITNESS and BIP16 are on and the selected input supplies a
  witness outside both templates.
* [X86.NewEngine.returns_witnessAbsent](X86/EngineWitnessAbsent.lean)
  checks the same path with an empty witness through the helper,
  tokenizer setup and transaction copy to a successful return.
* [X86.BuildWitness.returns_unexpected](X86/BuildWitnessReturn.lean)
  checks the nested recognizer return, conversion and helper
  return for a witness on an ordinary locking script.
* [X86.NewEngine.requestScriptsHash](X86/EnginePushPair.lean)
  checks the enabled P2SH match, calls the linked push-only helper,
  marks the engine and reaches the 48-byte pair allocation request.
  [parseScriptsHash](X86/EnginePushParsed.lean) follows both parser
  calls and shows the P2SH marker is still one at loop exit.
  [returns_hash](X86/EnginePushComplete.lean) follows the stack
  allocations and returns the marked engine with a nil error.
  [returns_notPushOnly](X86/EnginePushRejected.lean) checks the
  early constructor rejection and relates it to the spend verdict.
* [X86.NewEngine.returns_malformed_sig and returns_malformed_pk](X86/EngineParseRejected.lean)
  check a failing [parser call](X86/ParseRejected.lean) and the nil
  engine return. The boxed code 27 matches the malformed push, and
  [scriptCheck](Spend/ParseFailure.lean) rejects that input.
* [X86.Execute.firstNext](X86/ExecuteInvoke.lean) joins the
  [wrapper and loop](X86/ExecuteEntry.lean) to the first
  [Step](X86/ExecuteStep.lean). [ExecuteFrame](X86/ExecuteFrame.lean)
  proves that the stack space available to NewEngine and its parser
  covers these calls and their saved links.
* [X86.Execute.readFirst](X86/ExecuteReadFirst.lean) reaches
  executeOpcode for a complete first token of any width after
  construction. [readOpcode](X86/ExecuteReadOpcode.lean) also works
  at later represented positions and checks the full payload slice.
* With WITNESS and P2SH enabled,
  [X86.Execute.returns_payloadAbsent](X86/ExecutePayloadAbsent.lean)
  runs the push for an empty selected witness.
  [X86.Execute.returns_payloadUnexpected](X86/ExecutePayloadUnexpected.lean)
  returns constructor error 63 for a nonempty witness.
* [X86.Execute.returns_pushSequenceAbsent](X86/ExecutePushAbsent.lean)
  returns the last item's truth with WITNESS and P2SH enabled.
  [X86.Execute.returns_pushSequenceUnexpected](X86/ExecutePushUnexpected.lean)
  rejects a nonempty selected witness in the constructor.
* [X86.Execute.returns_pushLimitAbsent](X86/ExecutePushLimitWitness.lean)
  checks the first excess push with an empty selected witness.
  `returns_pushLimitUnexpected` proves constructor rejection
  for a nonempty witness before Execute can run.
* [X86.Execute.returns_pushSequenceOverLimit](X86/ExecutePushOverLimit.lean)
  returns error 16 on the first excess item and checks all three returns.
* [X86.EngineWitness.Split.agrees](X86/EngineWitnessSplit.lean)
  supplies the [constructor fields](X86/EngineWitnessSplitMemory.lean)
  and [parser inputs](X86/EngineWitnessSplitSetup.lean) for one
  nonempty push in each script. The same responder handles all four
  allocations, both DropN conversions and the error on a false top.
* [X86.Execute.OpcodeCall.dup](X86/ExecuteDupCharge.lean) follows a
  counted OP_DUP from executeOpcode through the table lookup and
  [DupN(1)](X86/ExecuteDupOne.lean) back to Step with nil error. With
  the write barrier off, a spare slot and depth 1 to 1,000, both top
  headers point to the same bytes. Step still has to check the new
  depth, which can be 1,001.
* [X86.Execute.PushReady.dup](X86/ExecuteDupStep.lean) reads the
  actual opcode and preserves the source payload through duplication.
  [X86.Execute.returns_dup](X86/ExecuteDupSpend.lean) checks the
  public result for one unlocking push and the locking byte OP_DUP.
  [X86.EngineWitness.Dup.agrees](X86/EngineWitnessDup.lean) supplies
  that caller for any selected input in the 2²¹-slot layout.
* [X86.EngineWitness.KeyHash.hash](X86/EngineWitnessDigestFinish.lean)
  checks the 20-byte result allocation and the linked call to Hash160.
  The callee receives the selected key slice and its original bytes.
* [X86.EngineWitness.KeyHash.request](X86/EngineWitnessHashRequest.lean)
  checks the linked pop and the first allocation call in opcodeHash160.
  The saved slice still points to the selected key bytes.
* [X86.EngineWitness.KeyHash.mapped](X86/EngineWitnessHashMapped.lean)
  checks the same two-push prefix with the executable opcodeHash160
  bytes present from the start and retained at the call.
* [X86.EngineWitness.KeyHash.sha256Reply](X86/EngineWitnessShaResult.lean)
  models the SHA-256 return on the selected public-key bytes. The
  digest and all three argument spill words survive arbitrary changes
  to the lower callee stack.
* [X86.EngineWitness.KeyHash.sha256](X86/EngineWitnessShaEntry.lean)
  checks Hash160's prologue and the direct CALL to Sum256 on the
  selected public-key bytes. Both caller links remain on the stack.
* [X86.EngineWitness.KeyHash.ripemd](X86/EngineWitnessRipemd.lean)
  checks the two vector copies from the modeled SHA-256 return.
  The pinned RIPEMD-160 wrapper receives all 32 digest bytes.
  Its Write and Sum methods remain mapped at entry.
* [X86.EngineWitness.KeyHash.ripemdWriteEntry](X86/EngineWitnessRipemdEntry.lean)
  checks the wrapper's guard and all stores into the 104-byte digest.
  Write receives the five initial chaining words, zero counters and
  the 32-byte SHA-256 result of the selected public key.
* [X86.EngineWitness.KeyHash.ripemdWriteReply](X86/EngineWitnessWriteResult.lean)
  shows how the modeled Write method buffers the incoming 32 digest bytes,
  returns a nil error and leaves the two original items intact.
* [X86.EngineWitness.KeyHash.ripemdSumReply](X86/EngineWitnessSumResult.lean)
  checks the call to Sum and its modeled return at +187. The caller's
  twenty output bytes equal RIPEMD-160 of SHA-256 of the selected key.
* [X86.EngineWitness.KeyHash.hashReturned](X86/EngineWitnessHashReturned.lean)
  checks the linked returns of Ripemd160 and Hash160. At opcodeHash160
  +103 the caller has the twenty HASH160 bytes of the selected key.
* [X86.EngineWitness.KeyHash.hashPublished](X86/EngineWitnessHashPublished.lean)
  checks the in-place HASH160 stack update. The two original
  pushes retain their bytes and the new top slice contains the
  twenty-byte hash of the second push.
* [X86.EngineWitness.KeyHash.hashStep](X86/EngineWitnessHashStep.lean)
  checks the three returns from OP_HASH160 to Step. Both words
  of the error are zero, and the three stack entries are unchanged.
* [X86.EngineWitness.KeyHash.hashReady](X86/EngineWitnessHashReady.lean)
  checks the depth after HASH160 and reaches the next Step at
  byte two with the signature, key and computed digest intact.
* [X86.EngineWitness.KeyHash.keyHashPushed](X86/EngineWitnessKeyHashPushed.lean)
  checks the direct push of the locking hash above the original
  signature, key and computed digest. Step resumes at byte 23.
* [X86.Execute.PushReady.enterEqualVerify](X86/ExecuteEqualCheck.lean)
  checks the additional x86-64 switch for opcodes 126 through
  153 and charges OP_EQUALVERIFY before its dispatch branch.
* [X86.Execute.memEqual](X86/ExecuteMemEqual.lean)
  checks the linked runtime comparison of two 20-byte slices. The
  returned low byte is one exactly when all twenty byte pairs match.
* [X86.EngineWitness.KeyHash.equalReady](X86/EngineWitnessEqual.lean)
  checks the four-item depth and enters Step at byte 23 on the same
  signature, key, digest and locking hash with EQUALVERIFY mapped.
* [X86.EngineWitness.KeyHash.equalDispatch](X86/EngineWitnessEqualDispatch.lean)
  follows the live operation through EQUALVERIFY dispatch at charge
  three, with both 20-byte inputs tied to the selected scripts.
* [X86.EngineWitness.KeyHash.equalCompared](X86/EngineWitnessEqualCompared.lean)
  checks the two stack removals and the linked comparison. The
  low byte of RAX is one exactly when HASH160 of the selected key
  matches the commitment.
* [X86.EngineWitness.KeyHash.equalPlaced](X86/EngineWitnessEqualPlaced.lean)
  returns the equality result to opcodeEqualVerify at +37 with the
  signature and public key still in the first two slots.
* [X86.EngineWitness.KeyHash.equalTested](X86/EngineWitnessEqualTested.lean)
  checks the x86-64 PopBool call inside abstractVerify and returns
  the actual hash comparison with both unlocking entries intact.
* [X86.EngineWitness.KeyHash.equalDecision](X86/EngineWitnessEqualDecision.lean)
  checks the two returns to dispatch on a match and the linked
  string helper call on a mismatch.
* [X86.EngineWitness.KeyHash.equalVerified](X86/EngineWitnessEqualVerified.lean)
  follows both OP_EQUALVERIFY branches back to dispatch, preserving
  the signature and public key. Mismatch carries error 21 and the
  21 bytes of `OP_EQUALVERIFY failed`.
* [X86.EngineWitness.KeyHash.equalFinished](X86/EngineWitnessEqualFinished.lean)
  checks the two returns to Step. A mismatch then returns error 21 to
  Execute's caller. A match reaches the next Step at OP_CHECKSIG.
* [X86.EngineWitness.KeyHash.checkSigDispatch](X86/EngineWitnessCheckSigDispatch.lean)
  checks the matching case through the linked call to opcodeCheckSig.
  The signature and key remain in their original scriptSig slots.
* [X86.EngineWitness.KeyHash.checkSigLoaded](X86/EngineWitnessCheckSigLoaded.lean)
  recovers the linked handler, stack helper, legacy verifier code
  and guard at that same call.
* [X86.EngineWitness.KeyHash.checkSigPopped](X86/EngineWitnessCheckSigPopped.lean)
  follows both stack calls inside CHECKSIG. The saved key and returned
  signature still point to their exact bytes in the selected scriptSig.
* [X86.EngineWitness.KeyHash.installedRequest](X86/EngineWitnessInstalled.lean)
  checks the btcd constructor and execution through the HASH160
  allocation request on any memory carrying the selected segments.
* [X86.EngineWitness.KeyHash.installedHash](X86/EngineWitnessInstalledHash.lean)
  checks HASH160 publication while preserving the constructor's
  transaction header and script headers over an installed image.
* [X86.Execute.enterBase](X86/ExecuteCheckSigEnter.lean)
  checks verifier selection and both clear loops from the second
  CHECKSIG pop, reaching newBaseSigVerifier with both slices.
* [X86.EngineWitness.KeyHash.installedEqual](X86/EngineWitnessInstalledEqual.lean)
  derives the tested EQUALVERIFY branch using the same two scripts and
  constructor fields for any memory containing the listed segments.
* [X86.EngineWitness.KeyHash.baseVerifier](X86/EngineWitnessBaseVerifier.lean)
  passes the selected signature and key to the legacy verifier constructor
  after a matching P2PKH hash. The zero flags and absent witness and taproot
  pointers come from the checked engine construction.
* [X86.EngineWitness.KeyHash.verifierTransaction_of_weight](X86/EngineWitnessVerifierTransaction.lean)
  takes a matching P2PKH spend to the x86-64 btcd verifier constructor with
  the selected input, stripped transaction and locking script in its actual receiver.
* [X86.Execute.enterValueParser](X86/ExecuteBasePath.lean)
  follows both linked x86-64 verifier calls to the signature and public-key
  parser, preserving both input slices and the engine.
* [X86.EngineWitness.KeyHash.verifierParser_of_weight](X86/EngineWitnessVerifierParser.lean)
  brings both selected script payloads and the stripped transaction to
  the actual x86-64 signature and key parser.
* [X86.EngineWitness.KeyHash.verifierEncoding_of_weight](X86/EngineWitnessVerifierEncoding.lean)
  follows the selected signature through its last-byte load and the
  linked call with the unmodified pointer and one byte less in length.
* [X86.EngineWitness.KeyHash.verifierKey_of_weight](X86/EngineWitnessVerifierKey.lean)
  checks the two nil encoding returns under clear flags and reaches
  ECDSAPubKeyParses with the actual selected public key.
* [X86.EngineWitness.KeyHash.verifierParsed_of_weight](X86/EngineWitnessVerifierParsed.lean)
  follows the matching legacy call through the modeled key parser and
  the checked branch. The signature parser receives just the prefix
  on key success. Each external call has independent private scratch.
* [X86.EngineWitness.KeyHash.verifierReturned_of_weight](X86/EngineWitnessVerifierReturned.lean)
  checks the x86-64 value parser's return to the caller. Two successful
  parse replies give the saved hash method. Either failure gives the
  linked `errECDSAParse` interface and its original 44-byte message.
* [X86.EngineWitness.KeyHash.verifierSelected_of_weight](X86/EngineWitnessVerifierSelected.lean)
  uses the actual error tag to select the x86-64 result path. Success
  keeps all 25 bytes of the active locking script and removes the
  last signature byte from the prefix length. Failure retains both
  words of the linked error.
* [X86.Execute.parseBaseResult](X86/ExecuteVerifierReturn.lean)
  checks both x86-64 parser returns through the saved +143 link.
  The caller's 112-byte record is zero on rejection. On success it
  holds the engine, both signature slices, key, script and method.
* [X86.EngineWitness.KeyHash.verifierRecord_of_weight](X86/EngineWitnessVerifierRecord.lean)
  follows the selected x86-64 parser back to the constructor. A
  successful return retains the receiver and both argument slices in
  the 112-byte verifier. A parse error excludes verification for any digest.
* [X86.Execute.selectedResult](X86/ExecuteConstructorBranch.lean)
  checks both x86-64 local copies of the parser record and the branch
  on its error tag. Each vector load observes both source words before
  either destination store.
* [X86.Execute.constructorReturn](X86/ExecuteConstructorReturn.lean)
  checks both exits to the x86-64 CHECKSIG caller. Both paths clear
  the entire 288-byte output. Success writes tag one and copies the
  complete base verifier, while failure forwards the parse error.
* [X86.EngineWitness.KeyHash.verifierConstructed_of_weight](X86/EngineWitnessVerifierConstructed.lean)
  returns from the x86-64 constructor at the selected input. A nil
  interface selects the actual base verifier and its hash-type byte.
  Failure forwards the original error and excludes independent ECDSA
  verification for every digest.
* [X86.Execute.copiedResult](X86/ExecuteObjectMove.lean)
  checks both x86-64 CHECKSIG copies of the 288-byte result.
  The handler reloads its engine and signature length and tests
  the interface returned by the constructor.
* [X86.EngineWitness.KeyHash.verifierCopied_of_weight](X86/EngineWitnessVerifierCopied.lean)
  recovers the active x86-64 verifier after both copies. The
  original engine, signature length and dispatcher link survive
  all earlier parser outcomes.
* [X86.EngineWitness.KeyHash.verifierRouted_of_weight](X86/EngineWitnessVerifierRouted.lean)
  follows the actual CHECKSIG interface test to sigVerifier.Verify
  with the local receiver or runtime.newobject with the linked script
  error type. Both paths retain the original transaction and operands.
* [X86.EngineWitness.KeyHash.verifierClassified_of_weight](X86/EngineWitnessVerifierClassified.lean)
  follows the x86-64 parse-error branch through the allocation and
  classification services to a zero CHECKSIG result. Matching parses
  still stop at the linked verifier entry.
* [X86.EngineWitness.KeyHash.verifierStored_of_weight](X86/EngineWitnessVerifierStored.lean)
  proves that either failed parse returns to the depth check
  with one empty slice. The same checked returns retain the
  original engine, opcode index four and cursor 25.
* [X86.EngineWitness.KeyHash.verifierRejected_of_weight](X86/EngineWitnessVerifierRejected.lean)
  proves either parser failure reaches the public Execute return
  with ErrEvalFalse and no items left. The successful parse path
  still reaches the linked signature verification method.
* [Spend.KeyHashFixture.xParseReject_of_weight](Spend/KeyHashFailedParseX86.lean)
  proves that a failed key or signature parse under a matching key hash
  gives the same false result in Script and in the checked x86-64 btcd
  return. The final RAX holds the non-nil error table for error 10.
* [Spend.KeyHashFixture.xLegacyDigest_of_weight](Spend/KeyHashLegacyX86.lean)
  reads the transaction, four slices and hash type from the
  [x86-64 receiver](X86/EngineWitnessLegacyCall.lean). When both
  parsers accept and the key hash matches, these fields give the
  legacy signing digest and the ECDSA arguments for Script.
* [Spend.KeyHashFixture.xLegacyBase_of_weight](Spend/KeyHashLegacyBaseX86.lean)
  checks the x86-64 legacy wrapper's tag branch. Its
  [linked call](X86/EngineWitnessLegacyMethod.lean) supplies the
  embedded receiver with the same transaction, signing arguments
  and legacy digest.
* [Spend.KeyHashFixture.xLegacyRemoval_of_weight](Spend/KeyHashLegacyRemovalX86.lean)
  reaches `removeSignature` in the linked x86-64 base verifier. The call
  supplies the selected program and full signature, including the method
  byte. Their contents determine the independent Script deletion result.
* [Spend.KeyHashFixture.xLegacyPattern_of_weight](Spend/KeyHashLegacyPatternX86.lean)
  checks `removeSignature` calling `pushEncoding` with the complete
  signature. The selected width determines a request for the exact
  number of bytes in the independent signature push.
* [Spend.KeyHashFixture.xLegacyHeader_of_weight](Spend/KeyHashLegacyHeaderX86.lean)
  follows a modeled byte allocation through all three checked
  `pushEncoding` header writers. At +247 the live bytes agree
  with the independent signature push header.
* [Spend.KeyHashFixture.xLegacyFind_of_weight](Spend/KeyHashLegacyFindX86.lean)
  follows the linked capacity check, modeled byte move and actual
  encoder return to the deletion call. Its two arguments are the
  selected program and the entire encoded signature.
* [X86.Execute.smallMemEqual](X86/ExecuteSmallEqual.lean)
  checks the linked scalar comparison on one to 63 bytes.
  Inputs shorter than eight bytes require permission to read both
  full words and the address tests for forward loads.
* [Spend.KeyHashFixture.xLegacyScan_of_weight](Spend/KeyHashLegacyScanX86.lean)
  reaches the first x86-64 btcd deletion test with the selected
  program, canonical signature push and separate empty output buffer.
* [X86.EngineWitness.KeyHash.FindMarked.resume](X86/EngineWitnessFindResume.lean)
  checks the x86-64 opcode reader at all five token boundaries
  and the exhausted cursor, then reloads the deletion loop state
  or selects the final branch.
* [X86.EngineWitness.KeyHash.FindTesting.advance](X86/EngineWitnessFindAdvance.lean)
  checks both x86-64 comparison paths and the opcode call.
  Only a full signature push matching the 20-byte commitment
  advances the cut to 23 and sets the deletion flag.
* [X86.EngineWitness.KeyHash.FindAt.scan](X86/EngineWitnessFindScan.lean)
  The x86-64 btcd deletion loop copies each retained interval, yielding the exact
  selected script code and change flag at the terminal test.
* [X86.EngineWitness.KeyHash.FindAt.removed](X86/EngineWitnessRemoved.lean)
  returns the x86-64 btcd script code and low deletion bit through both
  linked epilogues to the legacy base verifier.
* [Spend.KeyHashFixture.xLegacyRemoved_of_weight](Spend/KeyHashLegacyRemovedX86.lean)
  returns the selected script code and change flag on x86-64 btcd,
  keeping the caller's saved receiver and links under both allocation replies.
* [Spend.KeyHashFixture.xLegacyHash_of_weight](Spend/KeyHashLegacyHashX86.lean)
  checks the x86-64 btcd call to the legacy signature hasher with
  the selected transaction, method, input index and returned script code.
* [Spend.KeyHashFixture.xLegacyBranch_of_weight](Spend/KeyHashLegacyBranchX86.lean)
  checks the x86-64 btcd signing branch. The method byte and actual output count
  select the missing-output SINGLE path or the ordinary signing path.
* [Spend.KeyHashFixture.xLegacySingle_of_weight](Spend/KeyHashLegacySingleX86.lean)
  proves that missing-output SINGLE on x86-64 btcd returns the
  specified digest after the modeled zeroed allocation and the
  linked first-byte store and return.
* [Spend.KeyHashFixture.xLegacyStrip_of_weight](Spend/KeyHashLegacyStripX86.lean)
  reaches the first tokenizer call in removeOpcodeRaw with the actual
  result of signature deletion for every ordinary signing mode.
* [Spend.KeyHashFixture.xLegacyStripped_of_weight](Spend/KeyHashLegacyStrippedX86.lean)
  checks every token and the filter RET. Both possible signing programs
  are unchanged, including a pushed hash containing byte 171.
* [Spend.KeyHashFixture.xLegacyClone_of_weight](Spend/KeyHashLegacyCloneX86.lean)
  checks the call into shallowCopyTx and the first allocation request
  with the actual input count and selected transaction.
* [X86.Execute.cloneRequest](X86/ExecuteCloneRequest.lean)
  checks all eight local transaction fields through the input-record
  allocation request, given the output-table response state.
* [Spend.KeyHashFixture.xLegacyTyped_of_weight](Spend/KeyHashLegacyTypedX86.lean)
  derives all four allocation strides from the linked descriptors
  and models the first x86-64 pointer-table response.
* [Spend.KeyHashFixture.xLegacyInputs_of_weight](Spend/KeyHashLegacyInputsX86.lean)
  reaches the first x86-64 input test after two fresh pointer tables
  and the typed input-record allocation.
* [Spend.KeyHashFixture.xLegacyInputRows_of_weight](Spend/KeyHashLegacyInputRowsX86.lean)
  copies and publishes all x86-64 input rows in order and preserves
  them through the typed output allocation.
* [Spend.KeyHashFixture.xLegacyOutputs_of_weight](Spend/KeyHashLegacyOutputsX86.lean)
  copies all x86-64 output records in order and reaches the epilogue
  with both input and output tables intact.
* [Spend.KeyHashFixture.xLegacyCopied_of_weight](Spend/KeyHashLegacyCopiedX86.lean)
  checks the x86-64 transaction copy through its return to the signing
  caller with both complete arrays and the same signing inputs.
* [Spend.KeyHashFixture.xLegacyCursor_of_weight](Spend/KeyHashLegacyCursorX86.lean)
  checks the x86-64 signing caller through the first input index
  test with both copied arrays and the selected script intact.
* [Spend.KeyHashFixture.xLegacyScripts_of_weight](Spend/KeyHashLegacyScriptsX86.lean)
  checks x86-64 script replacement on the entire input array. The
  selected index keeps the signing script and all other slices become nil.
* [Spend.KeyHashFixture.xLegacyMode_of_weight](Spend/KeyHashLegacyModeX86.lean)
  checks all three x86-64 output counts after input script replacement.
  The selected transaction and script remain available.
* [Spend.KeyHashFixture.xLegacyBlanked_of_weight](Spend/KeyHashLegacyBlankedX86.lean)
  checks the x86-64 SINGLE output loop. Only the records before
  the selected index receive minus one and a nil script.
* [Spend.KeyHashFixture.xLegacySequences_of_weight](Spend/KeyHashLegacySequencesX86.lean)
  checks both x86-64 sequence loops. NONE and SINGLE clear only
  the other inputs. All modes reach the same input-slice test.
* [Spend.KeyHashFixture.xLegacyInputSlice_of_weight](Spend/KeyHashLegacyInputSliceX86.lean)
  checks the x86-64 ANYONECANPAY bit and both slice bounds.
  The selected input or the full table and the edited outputs reach +593.
* [Spend.KeyHashFixture.xLegacyPreimage_of_weight](Spend/KeyHashLegacyPreimageX86.lean)
  recovers the complete signing preimage and digest from the
  edited transaction and method at the x86-64 allocation site.
* [Spend.KeyHashFixture.xLegacyBuffer_of_weight](Spend/KeyHashLegacyBufferX86.lean)
  binds the ordinary x86-64 signing allocation to its array
  descriptor and proves the preimage survives in the returned state.
* [Spend.KeyHashFixture.xLegacyWriter_of_weight](Spend/KeyHashLegacyWriterX86.lean)
  checks the x86-64 DoubleHashRaw call. The closure captures
  the working transaction and saved four-byte method.
* [Spend.KeyHashFixture.xLegacyHashState_of_weight](Spend/KeyHashLegacyHashStateX86.lean)
  checks the x86-64 DoubleHashRaw prologue, the 120-byte digest
  allocation and the mapped Reset method at the resumed caller.
* [Spend.KeyHashFixture.xLegacyReset_of_weight](Spend/KeyHashLegacyResetX86.lean)
  checks the x86-64 driver's nested Reset and reads back all eight
  SHA-256 initial words through its saved digest pointer.
* [Spend.KeyHashFixture.xLegacyAssertion_of_weight](Spend/KeyHashLegacyAssertionX86.lean)
  checks the x86-64 driver's empty writer-cache lookup and the
  linked runtime.typeAssert call with both argument descriptors.
* [Spend.KeyHashFixture.xLegacyTable_of_weight](Spend/KeyHashLegacyTableX86.lean)
  models the x86-64 writer lookup response, retaining the digest
  and linked Write slot under arbitrary private stack use.
* [Spend.KeyHashFixture.xLegacyCallback_of_weight](Spend/KeyHashLegacyCallbackX86.lean)
  checks the x86-64 signing callback call with the captured message,
  initialized digest and linked writer method.
* [Spend.LegacyHashExample.signedAll_publicX86](Spend/LegacyHashAllX86.lean)
  checks the public x86-64 return for both ordinary
  transaction examples, including the failed signature equation.
* [Spend.KeyHashFixture.xOrdinaryExecute_of_weight](Spend/KeyHashOrdinaryPublicX86.lean)
  relates both x86-64 public outcomes to Script for matched,
  parsed key-hash spends with an ordinary legacy digest.
* [Spend.KeyHashFixture.xLegacySigner_of_weight](Spend/KeyHashLegacySignerX86.lean)
  follows the x86-64 signer to the original verifier with
  the independently computed legacy digest.
* [Spend.KeyHashFixture.xLegacyDriver_of_weight](Spend/KeyHashLegacyDriverX86.lean)
  follows the x86-64 double-hash return into the signing routine
  and reads the independent legacy digest from its caller slot.
* [Spend.KeyHashFixture.xLegacySecond_of_weight](Spend/KeyHashLegacySecondX86.lean)
  reads the independent legacy digest from the x86-64 driver
  stack after the measured second SHA call.
* [Spend.KeyHashFixture.xLegacySum_of_weight](Spend/KeyHashLegacySumX86.lean)
  follows the x86-64 driver from its live SHA stream into the
  one-shot SHA call with the first digest as its input.
* [Spend.KeyHashFixture.xLegacyMessage_of_weight](Spend/KeyHashLegacyMessageX86.lean)
  returns the x86-64 serializer to its driver with the exact
  ordinary legacy preimage in the SHA receiver.
* [Spend.KeyHashFixture.xLegacyTagWriter_of_weight](Spend/KeyHashLegacyTagWriterX86.lean)
  follows the x86-64 four-byte signing method through both
  returns to its SHA writer call.
* [Spend.KeyHashFixture.xLegacyTagMethod_of_weight](Spend/KeyHashLegacyTagMethodX86.lean)
  follows the x86-64 writer into PutUint32 with the measured
  signing method and four-byte allocation.
* [Spend.KeyHashFixture.xLegacyTagBuffer_of_weight](Spend/KeyHashLegacyTagBufferX86.lean)
  follows the measured x86-64 uint32 size table through the four-byte
  allocation with the complete transaction still in the running hash.
* [Spend.KeyHashFixture.xLegacyTagCall_of_weight](Spend/KeyHashLegacyTagCallX86.lean)
  checks the x86-64 binary writer entry with the actual
  signing method, live SHA receiver and linked byte-order slot.
* [Spend.KeyHashFixture.xLegacyReleased_of_weight](Spend/KeyHashLegacyReleasedX86.lean)
  returns the original buffer on the private x86-64 pool path
  and checks both frame returns through callback +60.
* [Spend.KeyHashFixture.xLegacyDefer_of_weight](Spend/KeyHashLegacyDeferX86.lean)
  follows the x86-64 deferred release to its private channel
  with both saved nil words and the same eight-byte slice.
* [Spend.KeyHashFixture.xLegacyBodyWritten_of_weight](Spend/KeyHashLegacyBodyWrittenX86.lean)
  checks the x86-64 transaction body return with the edited
  transaction encoding in SHA and the release still armed.
* [Spend.KeyHashFixture.xLegacyOutputsWritten_of_weight](Spend/KeyHashLegacyOutputsWrittenX86.lean)
  follows all x86-64 output records through their actual returns.
  SHA contains the version and both complete counted vectors.
* [Spend.KeyHashFixture.xLegacyOutputLength_of_weight](Spend/KeyHashLegacyOutputLengthX86.lean)
  checks the first active output script length at the x86-64
  variable writer, after the amount and before the payload.
* [Spend.KeyHashFixture.xLegacyOutputAmount_of_weight](Spend/KeyHashLegacyOutputAmountX86.lean)
  follows the first active x86-64 output amount from its
  record through the eight-byte SHA reply.
* [Spend.KeyHashFixture.xLegacyOutputWriter_of_weight](Spend/KeyHashLegacyOutputWriterX86.lean)
  checks the x86-64 output loop's first comparison. An active
  slot supplies its actual amount and script to WriteTxOutBuf.
* [Spend.KeyHashFixture.xLegacyOutputCount_of_weight](Spend/KeyHashLegacyOutputCountX86.lean)
  sends the edited output count after the full input vector
  through the x86-64 CompactSize writer.
* [Spend.KeyHashFixture.xLegacyInputsWritten_of_weight](Spend/KeyHashLegacyInputsWrittenX86.lean)
  checks the x86-64 input loop through the output branch and
  recovers the full counted input vector from the hash stream.
* [Spend.KeyHashFixture.xLegacyInputWritten_of_weight](Spend/KeyHashLegacyInputWrittenX86.lean)
  follows the x86-64 serializer through the first complete input,
  including its measured script payload and sequence.
* [Spend.KeyHashFixture.xLegacyScriptLength_of_weight](Spend/KeyHashLegacyScriptLengthX86.lean)
  sends the length of the first effective script through the
  x86-64 variable writer and returns from the nested count call.
* [Spend.KeyHashFixture.xLegacyOutpoint_of_weight](Spend/KeyHashLegacyOutpointX86.lean)
  follows the first x86-64 outpoint through the checked index
  write and return to its input writer. SHA now holds both fields.
* [Spend.KeyHashFixture.xLegacyInputHash_of_weight](Spend/KeyHashLegacyInputHashX86.lean)
  follows the nested x86-64 outpoint call and sends the first
  effective input’s transaction ID from the copied row to SHA Write.
* [Spend.KeyHashFixture.xLegacyInputWriter_of_weight](Spend/KeyHashLegacyInputWriterX86.lean)
  reaches the first x86-64 transaction input writer. Its argument
  contains the outpoint, script and sequence of the effective input.
* [Spend.KeyHashFixture.xLegacyCountWritten_of_weight](Spend/KeyHashLegacyCountWrittenX86.lean)
  appends the effective input count to the version and returns
  to the serializer with the measured body, SHA receiver and nil error.
* [X86.Execute.compactDispatch](X86/ExecuteCompactDispatch.lean)
  follows all three CompactSize arms below 2^32 to the writer
  read from the live interface. The count bytes and three error
  epilogues have separate readback and return proofs.
* [SerializerOutputs.bound](Spend/SerializerOutputs.lean)
  bounds every output prefix of the modified transaction by sixteen MiB.
  `start`, `step`, `fields` and `complete` specify the amounts and counted scripts in order.
* [SerializerInputs.bound](Spend/SerializerInputs.lean)
  bounds every input prefix of the modified transaction by four MiB.
  `start`, `step`, `fields` and `complete` specify its incremental encoding.
* [LegacyHashExample.invalidSingle_publicX86](Spend/LegacyInvalidPublicX86.lean)
  witnesses the checked public error-ten return for a signature
  that parses correctly but fails its verification equation.
* [KeyHashFixture.xLegacyExecute_of_weight](Spend/KeyHashLegacyExecuteX86.lean)
  follows either ECDSA verdict through the public x86-64 return
  when both parses succeed and SINGLE has no matching output.
* [LegacyHashExample.signedSingle_publicX86](Spend/LegacySignedPublicX86.lean)
  witnesses the nil public return and empty stack on the
  signed third input. Its checked pop preserves the verified byte.
* [LegacyHashExample.signedSingle_placed](Spend/LegacySignedPlacedX86.lean)
  checks the one-byte item, its stack header and three
  returns to Step on the signed third input.
* [LegacyHashExample.signedSingle_handler](Spend/LegacySignedHandlerX86.lean)
  reaches the true-item allocation and obtains a fresh zeroed
  byte for the signed x86-64 input.
* [LegacyHashExample.signedSingle_verdict](Spend/LegacySignedVerdictX86.lean)
  gives the signed x86-64 input a true return to CHECKSIG
  under an explicit ECDSA service and four checked returns.
* [LegacyHashExample.signedSingle_crypto](Spend/LegacySignedCryptoX86.lean)
  reaches the actual x86-64 ECDSA primitive on the signed input
  with all three slices and a true mathematical result.
* [LegacyHashExample.signedSingle_x86](Spend/LegacySignedDispatchX86.lean)
  proves that evaluating the three slices in the signed input's
  x86-64 checker record agrees with Script and yields true.
* [Spend.KeyHashFixture.xLegacyDispatch_of_weight](Spend/KeyHashLegacyDispatchX86.lean)
  follows the exceptional digest through the four local slices
  to the nil-cache checker call in x86-64 btcd.
* [Spend.KeyHashFixture.xLegacyInputCount_of_weight](Spend/KeyHashLegacyInputCountX86.lean)
  reaches the x86-64 CompactSize helper with the actual input
  count and the transaction version in the same SHA stream.
* [Spend.KeyHashFixture.xLegacyVersionWritten_of_weight](Spend/KeyHashLegacyVersionWrittenX86.lean)
  applies the scoped SHA writer to the measured version bytes.
  The x86-64 caller resumes with a four-byte stream prefix.
* [Spend.KeyHashFixture.xLegacyVersion_of_weight](Spend/KeyHashLegacyVersionX86.lean)
  follows the first x86-64 writer dispatch with the actual four
  bytes of the transaction version and the initialized SHA receiver.
* [Spend.KeyHashFixture.xLegacyBody_of_weight](Spend/KeyHashLegacyBodyX86.lean)
  reaches the x86-64 base transaction encoder with its initialized
  SHA writer, scratch slice and active release closure.
* [Spend.KeyHashFixture.xLegacyScratch_of_weight](Spend/KeyHashLegacyScratchX86.lean)
  follows the x86-64 empty receive through the checked allocator
  call and returns to the encoder with a zeroed eight-byte buffer.
* [Spend.KeyHashFixture.xLegacyReceive_of_weight](Spend/KeyHashLegacyReceiveX86.lean)
  reaches the x86-64 nonblocking receive with its loaded
  channel, five saved encoder arguments and a writable nil slice.
* [Spend.KeyHashFixture.xLegacyPool_of_weight](Spend/KeyHashLegacyPoolX86.lean)
  retains the initialized x86-64 buffer pool and loaded receive
  method alongside the signing preimage at the encoder entry.
* [Spend.KeyHashFixture.xLegacyEncoder_of_weight](Spend/KeyHashLegacyEncoderX86.lean)
  checks the x86-64 callback’s BtcEncode call with the edited
  receiver, live writer, protocol version zero and base encoding.
* [X86.EngineWitness.KeyHash.dispatch](X86/EngineWitnessHashCall.lean)
  checks the next Step through the call to opcodeHash160. The
  signature and both key slots still refer to the unlocking script.
* [X86.EngineWitness.KeyHash.selected](X86/EngineWitnessKeyHash.lean)
  checks two unlocking pushes and the first P2PKH instruction with
  the selected bytes. OP_HASH160 is next, with the key duplicated
  above the first item.
* [X86.Execute.returns_splitPush](X86/ExecuteSplitSpend.lean)
  checks the constructor and both Steps with one push per script.
  The final status follows the truth of the locking payload.
* [X86.Execute.FirstPush.switch](X86/ExecuteSwitch.lean)
  follows the first push through the script switch. Step starts
  script one at offset zero with the unlocking item still present.
* [X86.Execute.returns_pushSequence](X86/ExecutePushSpend.lean)
  follows a nonempty sequence of data pushes from NewEngine
  through the final pop, Boolean conversion and Execute return.
* [X86.Execute.returns_payload](X86/ExecutePayloadSpend.lean)
  checks both btcd returns for one nonempty data push. The
  [Boolean loop](X86/ExecutePopBytes.lean) distinguishes an early
  0x80 from a final one following only zeroes. False items take
  the checked ErrEvalFalse path.
* [X86.Execute.PushResult.condition](X86/ExecutePushCondition.lean)
  checks the final stack depth, clears the empty alternate
  stack and enters CheckErrorCondition with the last push intact.
* [X86.Execute.executePushSequenceFramed](X86/ExecuteUnlockLoop.lean)
  also preserves the selected engine's script pointer, version and
  other reads outside the dispatch loop's write regions.
* [X86.Execute.executePairDupHolding](X86/ExecuteSwitchPair.lean)
  preserves the engine prefix and both script headers through the
  script switch, then bounds all writes of the first locking DUP.
* [X86.Execute.executeSwitchSequence](X86/ExecuteSwitchSequence.lean)
  preserves up to 1,000 unlocking pushes through the script switch.
  [OP_DUP](X86/ExecuteSwitchDup.lean) copies the last slice header.
  With [two pushes](X86/ExecuteSwitchPair.lean) and more locking
  bytes, Step reenters at byte one with the three payload references.
* [X86.Execute.executePushSequence](X86/ExecutePushSequence.lean)
  checks every dispatch in the first selected script when it
  consists of up to 1,000 nonempty pushes. All prior stack
  items retain their slices through the final opcode return.
* [X86.Execute.FirstPush.secondPush](X86/ExecuteSecondPush.lean)
  checks the nonterminal Step return and dispatches the next
  push. The first slice survives and the second starts at the
  cursor established by the actual first token.
* [X86.Execute.newEngineFirstPush](X86/ExecutePushEntry.lean)
  follows a successful constructor through the first data push
  in scriptSig or, if scriptSig is empty, in scriptPubKey.
* [X86.Execute.pushStep](X86/ExecutePushPath.lean)
  follows a direct or length-prefixed push through both opcode
  returns. The stack gains the same slice and retains all prior
  items when it has spare capacity and the barrier is off.
* [ExecuteNext](X86/ExecuteNext.lean) checks the first tokenizer
  return on a nonempty locking script of one-byte opcodes with an
  empty unlocking script. [firstOpcode](X86/ExecuteOpcode.lean)
  follows that result to executeOpcode with the live record in RBX.
* [ExecuteChecks](X86/ExecuteChecks.lean) and
  [ExecuteContext](X86/ExecuteContext.lean) check the opcode range,
  conditional stack and Taproot context on x86-64.
  [firstDispatch](X86/ExecuteDispatch.lean) follows the initial
  one-byte token through those checks to dispatchOpcode.
* [ExecuteJump](X86/ExecuteJump.lean) checks the dispatcher spills and
  indexed jump. [firstHandler](X86/ExecuteHandler.lean) follows the
  initial token from Execute entry to the address selected by its byte
  in the pinned 256-entry table.
* [HandlerWith.pushNil](X86/ExecuteNilReturn.lean) follows the
  x86-64 OP_0 target through both returns to Step. With a free slot
  and the write barrier off, [skipNilGrowth and storeNil](X86/ExecuteNilSlot.lean)
  increment the existing depth and write three zero words in that slot.
* [firstZero](X86/ExecuteZero.lean) checks the inlined OP_0 push
  and both returns to Step. [ExecuteZeroPush](X86/ExecuteZeroPush.lean)
  and [ExecuteZeroFrame](X86/ExecuteZeroFrame.lean) show that the
  stack now holds a single nil slice and the saved links survive.
* [repeatNext](X86/ExecuteRepeat.lean) checks the nonterminal Step
  return and reentry. [secondAfterZero](X86/ExecuteSecondToken.lean)
  reaches the second token after OP_0 on a bounded width-one locking
  script. The first item and caller saves remain intact.
  [returns_zeroNop](X86/ExecuteNopSpend.lean) follows the second
  dispatch and the checked false-stack return for OP_0 OP_NOP.
  [returns_zeroNops](X86/ExecuteNops.lean) proves the same rejection
  with one through 201 OP_NOPs. The loop checks each opcode and
  preserves the nil item left by OP_0.
* [dropAfterZero](X86/ExecuteDrop.lean) reaches DropN with count
  zero for an empty unlocking script and a single OP_0.
  [ExecuteDropFields](X86/ExecuteDropFields.lean) supplies the
  engine fields and cursor to the [Step checks](X86/ExecuteLimit.lean).
* [zeroDropped](X86/ExecuteDropped.lean) follows the first OP_0
  through DropN and back to Step. [ExecuteDropBox](X86/ExecuteDropBox.lean)
  checks the stack writes and return. [ExecuteDropRuntime](X86/ExecuteDropRuntime.lean)
  reuses the constructor's three-word conversion contract for error 28.
* [zeroCondition](X86/ExecuteCondition.lean) reaches the final
  condition call with the single nil item intact. [ExecuteFinish](X86/ExecuteFinish.lean)
  checks the Step return and loop call. [ExecuteSaved](X86/ExecuteSaved.lean)
  and [ExecutePostDrop](X86/ExecutePostDrop.lean) track the caller
  slots and the engine through the four updates shared with RV64.
* [zeroObserved](X86/ExecuteObserve.lean) reaches the false
  Boolean at the final check. [ExecuteCheckEntry](X86/ExecuteCheckEntry.lean)
  and [ExecuteToPop](X86/ExecuteToPop.lean) check the calls to
  PopBool and nipN. [ExecuteNip](X86/ExecuteNip.lean) removes the
  exact slice and [ExecutePop](X86/ExecutePop.lean) checks the
  return for an empty item.
* [X86.Execute.returns_zero](X86/ExecuteZeroSpend.lean) connects
  NewEngine and Execute to `scriptCheck_zero`. [ExecuteFalse](X86/ExecuteFalse.lean)
  checks the linked error construction. [ExecuteFalseBox](X86/ExecuteFalseBox.lean)
  proves that the conversion supplies error 10 and [ExecuteFalseReturn](X86/ExecuteFalseReturn.lean)
  checks the three returns to the public caller. The same restrictions
  as on RV64 apply to the machine flags and runtime calls.
* [X86.Execute.firstNumber](X86/ExecuteNumberStack.lean) follows
  [OP_1 through OP_16](X86/ExecutePositiveEntry.lean) from Execute
  to the [PushInt allocation](X86/ExecuteNumberEntry.lean). At call
  entry, the saved integer is the opcode byte minus 80.
* [X86.Execute.firstPushed](X86/ExecuteNumberResult.lean) follows the
  [allocation](X86/ExecuteNumberCall.lean) and [saved arguments](X86/ExecuteNumberLive.lean)
  through the [byte loop](X86/ExecuteNumberBytes.lean), [capacity check](X86/ExecuteNumberEncode.lean),
  [append](X86/ExecuteNumberPush.lean) and [return](X86/ExecuteNumberReturn.lean).
  A one-byte slice containing the number occupies the first stack slot.
* [X86.Execute.firstPositive](X86/ExecutePositive.lean) uses the
  [saved frames](X86/ExecutePositiveFrame.lean) to return to Step.
  The [engine fields](X86/ExecutePositiveState.lean) select a
  [zero-count drop](X86/ExecutePositiveDrop.lean) on the alternate
  stack. The [payload](X86/ExecutePositiveData.lean) survives this call,
  the [condition call](X86/ExecutePositiveCondition.lean) and the
  [pop](X86/ExecutePopPositive.lean). [X86.Execute.positiveObserved](X86/ExecuteObservePositive.lean)
  proves that PopBool returns true from the actual byte.
* [X86.Execute.returns_positive](X86/ExecutePositiveSpend.lean)
  connects NewEngine and Execute to the selected input and spent coin.
  The [final check and two callers](X86/ExecutePositiveReturn.lean)
  return both nil error words through the checked links.
  [returns_numberSuffix](X86/ExecuteNumberSuffix.lean) permits up to
  201 trailing OP_NOPs. The final Boolean check reads the original
  encoded number after the loop and ignored error conversion.
  [returns_zeroOverLimit](X86/ExecuteOverLimit.lean) and
  [returns_numberOverLimit](X86/ExecuteOverNumber.lean) check the
  count error on the 202nd OP_NOP. The item stays on the stack.
* [RV64](RV64/NewEngine.lean) and [x86-64](X86/NewEngine.lean) each
  prove `enter` from the linked constructor to the conversion helper
  with code 10 and a 16-byte string header for the 44-byte message.
* [Box](Spend/Box.lean) derives the three result fields from a copy
  contract for an arbitrary 24-byte value. The helper preserves
  specified caller bytes and supplies aligned non-nil storage outside
  the full constructor frame.
* [RV64](RV64/EngineResult.lean) and [x86-64](X86/EngineResult.lean)
  each prove `returns_empty` with sufficient stack. Each access
  outside the helper is checked. The constructor returns a nil engine
  and a non-nil error to the saved caller. Every protected read
  outside the frame retains its entry value.

Why it matters: Both empty scripts and a single OP_0 yield false.
In the first case the constructor rejects before creating an engine.
In the second it returns an engine and Execute rejects after popping
the empty item. The two paths require different proofs.

## Core interpreter entry

[CoreStackImages](CoreStackImages.lean) records the Core stack removal
helper and the addresses of both 24-byte Boolean vectors in BSS. The
caller supplies the initialized contents.

[EvalImages](EvalImages.lean) contains both linked EvalScript bodies
and the separate x86-64 cold section. [SpendImages](SpendImages.lean)
also identifies the static objects, guard words and runtime helpers.
[CoreHashImages](CoreHashImages.lean) binds the constructor, Write
and Finalize functions for SHA-256 and RIPEMD-160 on both targets.

Checked claims:

* [Guard.returns_initialized](RV64/Guard.lean) proves the linked
  RV64 C++ guard helper returns zero on a nonzero first byte. It
  preserves memory, the stack and every register except x10 and x15.
* [Eval.start](RV64/EvalEntry.lean) checks the stack saves, canary
  load and first guard call. [Eval.initialized](RV64/EvalGuards.lean)
  follows all four calls and returns through the version test entry.
  The proof preserves the live arguments and saved caller state.
  [Region](Region.lean) ties each byte range to the full loaded image.
* [Eval.returns_empty](RV64/EvalEmpty.lean) proves that a base-version
  call on an empty script succeeds, restores the RV64 caller and
  returns through the linked instruction. [Eval.setup](RV64/EvalCursor.lean)
  handles inline and external storage. [Eval.skip](RV64/EvalLoop.lean)
  follows both error pointer paths. [Eval.cleanup](RV64/EvalReturn.lean)
  checks the canary before restoring the saved registers.
* [Eval.firstIteration](RV64/EvalFirst.lean) reaches the first loop
  iteration from the linked entry on a nonempty base script of up to
  10,000 bytes. [Eval.bounds](RV64/EvalCursor.lean) recovers the data
  and end pointers. [Eval.testCursor](RV64/EvalLoop.lean) checks
  the size and saves the minimal-push flag on both status paths.
* `Eval.Returned.fields` gives the caller the initial code separator
  position and initialization bit, and zero in a separate error slot
  when one is provided.
* [Memset.arrives](RV64/Memset.lean) proves that the RV64 linker
  stub loads the resolved address from the pinned jump slot, preserves
  the arguments and transfers control to the library function.
* [Verify.enter](RV64/VerifyStart.lean) reaches that stub with a
  32-byte zero fill request. The witness guard has already been
  initialized and SIGPUSHONLY is off. The six pointer fields of the
  two work vectors are zero. The caller's registers and canary are
  saved above them.
* [Verify.prepareSig and Verify.preparePk](RV64/VerifyPairs.lean)
  each follow two calls to the resolved memset and the intervening
  stores. Each segment reaches the linked EvalScript with its own
  script, execution data and link. Both preserve the empty work
  stacks and caller saves under the [fill contract](RV64/MemsetRuntime.lean).
* [Verify.returns_empty](RV64/VerifyEmpty.lean) proves that the linked
  RV64 verifier returns false when both programs are empty. It checks
  both [interpreter calls](RV64/VerifyEval.lean), both [P2SH branches](RV64/VerifyCopy.lean)
  and the [stack test and return](RV64/VerifyReject.lean). The verdict
  agrees with `scriptCheck` for every witness on these inputs.
* [verify_prefix](X86/SpendDecode.lean) checks 184 instructions through
  the first x86-64 VerifyScript return. Both evaluation calls target
  the pinned EvalScript. Jumps inside this prefix land at instruction
  starts. Six other targets lie beyond the prefix.
* [movaps_unaligned](X86/SpendDecode.lean) shows that a misaligned
  MOVAPS store cannot retire.
* [btReg_step](X86/BtReg.lean) checks the register-indexed BT
  used by EvalScript at +608. The low six bits select CF from
  the 64-bit base. Any known ZF survives. Memory operands and
  shorter widths for this form fail to decode.
* [cmove_step](X86/Cmove.lean) checks that the linked 64-bit
  register CMOVE uses ZF to select the matching source and stops
  if ZF is unavailable. This form rejects memory operands.
* [pushFrame_execute](X86/PushFrame.lean) checks the eight-byte source
  and destination of an RBP-relative push with a signed 32-bit displacement.
  The two linked instructions pass the error pointer and checker to EvalChecksig.
* [storeWord_step](X86/StoreWord.lean) checks the PUSHDATA2 length store.
  The linked builder writes R13W to the two bytes at R12.
  A REX.W override or a missing SIB byte fails to decode.
* [shrOne32_step](X86/ShiftOne.lean) checks the signature builder’s
  32-bit right shift by one. The linked ADD replaces the flags without
  consulting them.
* [movdqa_load](X86/Movdqa.lean) checks the two words loaded
  by a RIP-relative MOVDQA. The source must be 16-byte aligned
  and all 16 bytes must be readable. The three linked loads
  address the initial SHA-256 and RIPEMD-160 words.
* [repStosq_forward](X86/RepStosq.lean) checks a forward REP STOSQ.
  RAX fills each complete word of the writable range. RCX becomes
  zero, RDI advances by the byte count and the direction flag stays
  clear. [resume_direction](X86/VerifyResponder.lean) shows that
  the synthetic SysV return clears DF for any incoming state.
* [X86.Eval.initialized](X86/EvalGuards.lean) checks the linked entry,
  six register saves, seventh argument on the stack, TLS canary and
  all four initialized guard tests. [Eval.part_eq](X86/EvalEntry.lean)
  identifies the cached 166 bytes with the loaded interpreter prefix.
* [X86.Eval.version](X86/EvalVersion.lean) proves that the base
  version passes the combined check. `versionSlots` also preserves
  the stack pointer and flags. [Eval.position](X86/EvalCursor.lean)
  checks the initial cursors and end for scripts up to 10,000 bytes
  in either storage mode. `Eval.setup` specializes the same paths to
  empty scripts. [require_movaps](X86/Tactic.lean)
  separates the alignment check from the two stored words.
* [X86.Eval.skip](X86/EvalLoop.lean) proves that the empty interpreter
  skips the opcode loop with or without an error slot. The same
  `testLoop` proof takes the nonempty branch after initializing the
  execution data and saving the minimal-push flag.
  [Eval.cleanup](X86/EvalReturn.lean) checks the canary, restores six
  registers and returns to the caller. [Eval.returns_empty](X86/EvalEmpty.lean)
  proves success from the linked entry. With separate outputs,
  `Returned.fields` gives the code separator position, its initialized
  flag and the optional error code.
* [X86.Verify.start](X86/VerifyEntry.lean) verifies the caller frame.
  [Verify.enter](X86/VerifyWitness.lean) selects the witness with
  the static guard initialized and skips the policy check when
  SIGPUSHONLY is off. [Verify.first and Verify.second](X86/VerifyCalls.lean)
  reach the same linked interpreter with the input and spent output
  scripts respectively. Each call passes its own execution data and
  pushes the error pointer and return word.
* [Verify.intact](X86/VerifyFrame.lean) preserves the verifier's
  inputs, vectors and saved registers. [Context.after](X86/VerifyContext.lean)
  carries the initialized guards and canary through each call.
  [Verify.evaluate](X86/VerifyEval.lean) checks the interpreter
  return at the pushed link. [Verify.both](X86/VerifyCopy.lean)
  proves both returns with the P2SH bit either set or clear.
* [X86.Verify.topItem](X86/VerifyTruth.lean) checks the Boolean
  conversion of a nonempty stack's last item. It branches according
  to `Script.castToBool` for every represented length below 2³¹,
  including empty items and negative zero.
* [X86.Verify.runPositive](X86/VerifyPositive.lean) derives the true
  branch from the second interpreter call on OP_1 through OP_16.
  It uses the allocated byte and header for the actual reads.
* [X86.Verify.destroyOne](X86/VerifyDestroy.lean) checks the payload
  pointer of one stack element. The linked calls pass the payload
  capacity when present and 24 bytes for the vector allocation.
* [X86.Verify.returns_sequenceOverLimit](X86/VerifyStackExcessSpend.lean)
  preserves status seven through cleanup when the interpreter
  rejects at depth 1,001. The verifier skips the truth scan.
* [X86.Verify.returns_splitPush](X86/VerifySplitSpend.lean)
  checks both returns, the top item and cleanup for one push per
  script at zero flags. The verifier agrees with `scriptCheck`.
* [X86.Verify.SequencePool.Split.agrees](X86/VerifySplitPool.lean)
  constructs that caller and the service replies from the selected
  input and coin. With one push of 1 to 520 bytes per script, the
  linked verifier returns to `0x5000` after releasing both items.
* [Core.SplitScript.scripts](Core/SplitScript.lean) installs the
  selected `scriptSig` at `0x2100` for both Core callers.
  [RV64.VerifySplitFixture.unlocking](RV64/VerifySplitFixtureScripts.lean)
  identifies the unlocking bytes, and
  [pushLibrary](RV64/VerifySplitFixtureStack.lean) supplies the
  resolved copy service for multi-byte unlocking payloads.
* [X86.Verify.returns_sequence](X86/VerifySequenceSpend.lean)
  checks both interpreter calls and the final verdict on the
  x86-64 verifier for up to 1,000 nonempty pushes.
* [X86.Verify.MainStack.test](X86/VerifyStackTest.lean) scans the
  last occupied slot even when the array has spare capacity.
  [finishStackChoice](X86/VerifyStackBranches.lean) follows
  the selected branch through the status write and all releases.
* [X86.Verify.finishStack](X86/VerifyStackFinish.lean) releases each
  nonempty payload and the header array before returning the saved
  verdict with the caller's retained bytes outside the spills.
* [X86.Verify.finishPair](X86/VerifyPairReturn.lean) checks the
  two payload releases and a final release of both headers together.
* [X86.Verify.finishOne](X86/VerifyRelease.lean) returns the saved Boolean
  and restores the caller after the two possible releases. The runtime
  preserves the active verifier frame and can reuse dead interpreter storage.
* [X86.Verify.returnDecision](X86/VerifyOutcome.lean) preserves the
  optional status, verdict and live caller reads through both releases.
* [X86.Verify.finishShort](X86/VerifyShort.lean) follows the true
  stack branch through the short-script template checks, optional
  witness rejection and final return.
* [X86.Verify.lockingFixed](X86/VerifyPositiveData.lean) identifies
  which verifier slots survive the second interpreter call. The result
  supplies the allocation sizes and a separate stack element.
* [X86.Verify.Continuation.finish](X86/VerifyContinuation.lean) uses
  the positive interpreter result to recover both template inputs,
  the saved caller and the two release requests.
* [X86.Verify.fromPositivePk](X86/VerifyFromPk.lean) proves the
  `scriptCheck` verdict from the second interpreter entry for an empty
  unlocking script and a single OP_1 through OP_16.
* [X86.Verify.reachPk](X86/VerifyReachPk.lean) checks the path from
  verifier entry through the empty unlocking call and optional copy.
  The verifier retains the original witness selection and P2SH bit.
* [X86.Verify.Locking.program](X86/VerifyLocking.lean) supplies the
  original locking script to the second interpreter in both layouts.
* [X86.Verify.Suffix.continuation](X86/VerifySuffix.lean) combines
  the actual saved fields and the supplied script, witness and live
  regions to prepare the checks after the locking interpreter.
* [X86.Verify.PushInputs.positive](X86/VerifyNumeric.lean) derives
  the positive push setup from the original code and data, the two
  helper frames and the empty main stack created by the verifier.
* [X86.Verify.returns_positive](X86/VerifyPositiveSpend.lean)
  starts at x86-64 VerifyScript entry for an empty scriptSig and
  a single OP_1 through OP_16. It returns the selected input's
  `scriptCheck` verdict with status zero or 42, restores the caller
  and preserves protected reads across both allocations and releases.
* [X86.Memmove.arrives](X86/Memmove.lean) checks the RIP-relative
  jump through the resolved ELF slot. [Memmove.invoke](X86/MemmoveRuntime.lean)
  uses a SysV contract to copy a legal payload into fresh storage
  while preserving the return slot and live bytes.
* [X86.StackCopy.request](X86/StackCopyEntry.lean) checks the first
  copy insertion through its request for one 24-byte element.
* [X86.StackCopy.insert](X86/StackCopyData.lean) installs a single
  empty item without allocating a payload or relocating any items.
* [X86.StackCopy.copyGrowth](X86/StackCopyGrowCopy.lean)
  checks the payload copy into a new slot at the end of
  a full stack, with a separate allocation for its bytes.
* [X86.StackCopy.returns_growth](X86/StackCopyGrowthReturn.lean) doubles
  a full array of one to 1,000 headers, copies the new item, releases
  the old array and returns with all headers in order.
* [X86.StackCopy.fromRequest](X86/StackCopyGrowth.lean)
  checks relocation of earlier elements in order, preserving
  the new item and all protected reads through the loop.
* [X86.StackCopy.returns_payload](X86/StackCopyReturn.lean) follows
  two allocations, copies one to 520 bytes and returns the new
  stack with one item. [The copy](X86/StackCopyPayload.lean)
  handles one byte inline and reaches the resolved memmove for
  longer items. [Publication](X86/StackCopyFilled.lean) preserves
  every byte of the item.
* [X86.StackCopy.returns_first](X86/StackCopy.lean) returns through
  the caller's link with a single empty item, an unchanged source
  header and the saved registers restored.
* [SecondCall.read](X86/EvalPayloadReadAgain.lean) accepts a
  partially filled vector. [finishAfterLimit](X86/EvalPayloadFinish.lean)
  releases the reader at its capacity after the depth check.
* [X86.Eval.Payload.returns_sequenceOverLimit](X86/EvalPayloadExcess.lean)
  checks the depth error after publication of the 1,001st item.
  The interpreter releases the reader and returns false with the
  occupied headers still available for destruction.
* [X86.Eval.Payload.returns_sequence](X86/EvalPayloadSequence.lean)
  returns the occupied stack in order and releases the reader
  for any nonempty sequence of pushes within the stated limits.
* [X86.Sequence.linkedResponse](X86/EvalPayloadSequenceAllocator.lean)
  checks both allocator stores, the modeled malloc return and the
  linked RET to the spare insertion.
* [X86.Sequence.SpillRuntime](X86/EvalPayloadSequenceSpill.lean)
  permits two allocator saves below the call link while retaining
  full disjointness of the stack, reader and new allocation.
* [X86.Sequence.Current.step](X86/EvalPayloadSequenceStep.lean)
  reads and inserts the next token, preserving the earlier stack
  entries and the unconsumed suffix.
* [X86.Eval.Payload.fullPush](X86/EvalPayloadFull.lean) checks
  an insertion into a full stack and rejoins the depth test after
  moving all the earlier headers.
* [X86.Eval.Payload.sparePush](X86/EvalPayloadSpare.lean) writes
  one new slot without relocating the existing stack. `spareLimit`
  checks the depth comparison at the following branch.
* [X86.Eval.Payload.returns_pair](X86/EvalPayloadPairRun.lean) proves
  the interpreter returns with two payloads matching the independent
  evaluator after releasing the active reader buffer.
* [X86.Eval.Payload.secondReturned](X86/EvalPayloadTwoReturn.lean)
  follows the release of the old array and restores the interpreter
  with two stack entries and the cursor past both pushes.
* [X86.Eval.Payload.secondGrowth](X86/EvalPayloadTwo.lean)
  preserves both payloads in the new stack from the actual
  EvalScript entry until the old storage is ready for release.
* [X86.Eval.Payload.secondInsertion](X86/EvalPayloadAppend.lean)
  checks the second push up to the linked insertion call,
  with both payloads and the exact reader capacity.
* [X86.Eval.Payload.AtAppend.request](X86/EvalPayloadReserve.lean)
  checks the 48-byte allocation request after one previous
  element. A full vector of depth n requests 48 times n bytes.
* [X86.Eval.Payload.second](X86/EvalPayloadBoth.lean) follows
  the second read through its return. It preserves the first
  stack item and checks reuse or replacement of the reader buffer.
* [X86.Eval.Payload.secondReader](X86/EvalPayloadSecond.lean)
  reaches the second reader call for any nonempty suffix after a
  nonempty push. The stack item and the reader buffer retain the
  first payload in distinct allocations.
* [X86.Eval.Payload.finishBounded](X86/EvalPayloadFinish.lean) checks
  the final depth, status and reader release for at most 1,000 items
  and an empty alternate stack.
* [X86.Eval.Payload.returns_single](X86/EvalPayloadReturn.lean)
  follows the reader, stack insertion and release of the reader
  buffer through the interpreter return. The single item matches
  the result of Script.eval for any direct or prefixed push of one
  to 520 bytes.
* [X86.Eval.Payload.ready](X86/EvalPayloadReady.lean) follows the
  first nonempty push from EvalScript to the linked stack copy
  with a null stack, the actual source bytes and the saved link.
* [X86.Eval.Copy.insert](X86/EvalCopy.lean) checks the arguments,
  allocation request and return link of the first copy insertion.
* [X86.Eval.Copy.returns_zero](X86/EvalCopyReturn.lean) proves that
  EvalScript succeeds with a single empty stack item on OP_0 with
  MINIMALDATA off. It shares the last iteration and return proof
  with the positive constants.
* [X86.Verify.finishZero](X86/VerifyZero.lean) checks the false
  result of the top item test, the error write and the release of
  the single 24-byte stack allocation.
* [X86.Verify.pairTest](X86/VerifyPairChoice.lean) checks both
  interpreter calls and reads the truth value from the second slot.
* [X86.Verify.returns_pair](X86/VerifyPairSpend.lean) proves the
  two-push verdict and the optional status after all three deletes.
* [X86.Verify.returns_payload](X86/VerifyPushSpend.lean) checks
  VerifyScript for an empty scriptSig and one nonempty locking
  push. The checked return distinguishes false data, unexpected
  witness and success and agrees with scriptCheck in every case.
* [X86.Eval.Dup.route](X86/EvalDupDispatch.lean) charges an active
  OP_DUP with room in the operation count. It shares the checked
  [count](X86/EvalNopCount.lean) and [dispatch](X86/EvalNopDispatch.lean)
  with OP_NOP. Entry 39 reaches EvalScript offset 6656.
  [Dup.request](X86/EvalDupRequest.lean) reads a single stack item
  of 1 to 520 bytes, clears the temporary vector and calls operator
  new for its exact length. This proof stops at the allocation request.
* [X86.Eval.Dup.enter](X86/EvalDupEntry.lean) checks the single
  OP_DUP from interpreter entry to its handler with the cursor at
  the script end. Separate proofs check [temporary setup](X86/EvalDupPrepare.lean),
  the [byte store or memmove request](X86/EvalDupTransfer.lean),
  publication and the [growth call](X86/EvalDupGrowCall.lean)
  for a full stack. The [sized delete and continuation](X86/EvalDupRelease.lean)
  use the temporary's exact capacity and rejoin the depth test.
* [X86.Eval.Dup.handlerToDepth](X86/EvalDupHandler.lean) checks the
  whole handler on a full one-item array, given the reached runtime
  replies and a payload of 1 to 520 bytes. It retains that payload,
  [copies it into a temporary](X86/EvalDupInvoke.lean), then
  [grows the array](X86/EvalDupGrowth.lean) with a fresh second copy.
  It releases the temporary and reaches offset 723 with two items
  and an empty alternate stack.
* [X86.Eval.Dup.returns_dup](X86/EvalDupReturn.lean) checks the
  interpreter return with separate storage for both copies of
  the inherited item. [X86.Verify.returns_dup](X86/VerifyDupSpend.lean)
  applies that return to a selected scriptSig push followed by
  OP_DUP. [The concrete caller](X86/VerifyDupPool.lean) provides
  both scripts, the dispatch table and the runtime replies. With
  all flags clear the verifier reports success or EVAL_FALSE from
  the original payload after releasing both copies and the array.
* [X86.Verify.reachUnlockSequence](X86/VerifyUnlockLock.lean) passes
  up to 1,000 nonempty data pushes from scriptSig to scriptPubKey.
  [reachKeyHashDup](X86/VerifyUnlockKeyHash.lean) checks entry to
  the locking OP_DUP with the signature and public key bytes in
  separate slots. The suffix starts at OP_HASH160. This claim stops
  before the duplication, hash comparison and signature check.
  [The concrete caller](X86/VerifyUnlockPoolKeyHash.lean) supplies
  both prevector objects, the linked dispatch table and every
  service response for these two pushes.
* [X86.Verify.DupPrefix.copyKey](X86/VerifyUnlockCopy.lean) continues
  that prefix through the linked OP_DUP handler with explicit runtime
  replies. The two inherited headers fill the array. The handler
  doubles its capacity to four, keeps the signature and key, then
  appends an independent copy of the key. At EvalScript+723 the
  cursor still points to OP_HASH160 and the full suffix survives.
  [SequencePool.KeyHash.duplicate](X86/VerifyUnlockPoolCopy.lean)
  supplies these responses on the same concrete input. It checks
  all three slots and proves the two key ranges are disjoint.
* [X86.Verify.SequencePool.KeyHash.enterHash](X86/VerifyUnlockPoolHash.lean)
  follows the next checked read and dispatch to EvalScript+2564.
  Both operations are charged. The three stack payloads and 23
  unread bytes survive to the start of OP_HASH160.
* [X86.Verify.SequencePool.KeyHash.acquire](X86/VerifyUnlockDigest.lean)
  follows the 20-byte branch to the actual operator new call. The
  deterministic service returns disjoint storage for the digest.
  At EvalScript+2675 the three stack items and locking bytes remain
  intact and the digest vector is still empty.
* [X86.Verify.SequencePool.KeyHash.beginSha](X86/VerifyUnlockSha.lean)
  checks the overlapping stores that zero all 20 result bytes.
  The OP_HASH160 branch reaches EvalScript+9537 with the copied
  key readable and the 104-byte SHA workspace ready for clearing.
* [X86.Verify.SequencePool.KeyHash.callSha](X86/VerifyUnlockShaConstructor.lean)
  follows the allocator's clear direction flag through the forward
  store. The linked SHA-256 constructor receives thirteen zero
  words and the copied key remains readable in its own allocation.
* [X86.Verify.SequencePool.KeyHash.writeSha](X86/VerifyUnlockShaWriter.lean)
  checks the constructor's return and the call to SHA-256 Write.
  The eight words match `Sha256.initialHash`, the count is zero
  and the readable input range contains the second unlocking push.
  [Writing.initial](X86/VerifyUnlockShaInitial.lean) recovers the
  common eight-word SHA state at the receiver address in RDI.
* [X86.Verify.SequencePool.KeyHash.callRipemd](X86/VerifyUnlockShaThrough.lean)
  follows the checked caller through the modeled SHA-256 Write and
  Finalize replies. At RIPEMD-160 constructor entry R14 selects the
  SHA-256 digest of the second unlocking push.
* [X86.Verify.SequencePool.KeyHash.hashReturned](X86/VerifyUnlockHashReturned.lean)
  checks the RIPEMD-160 constructor and the calls to both modeled
  methods. The result vector holds HASH160 of the second unlocking
  push. The three original stack items are still in place.
* [X86.Verify.SequencePool.KeyHash.afterDrop](X86/VerifyUnlockHashRemoved.lean)
  checks the pop and sized delete of the key copy. The original
  signature and key remain in the array while the digest stays in
  a separate vector.
* [X86.Verify.SequencePool.KeyHash.copyResult](X86/VerifyUnlockHashCopied.lean)
  checks the allocation and linked bulk copy that put all 20 bytes
  of HASH160 at the retired key copy's address. The signature and
  original key stay live.
* [X86.Verify.SequencePool.KeyHash.stackHash](X86/VerifyUnlockHashComplete.lean)
  checks that the linked caller publishes the 20-byte digest,
  releases the temporary and passes the depth test. The three owned
  slots hold the signature, key and HASH160 of that same key.
* [X86.Verify.SequencePool.KeyHash.readCommitment](X86/VerifyUnlockReadCommitment.lean)
  follows the next GetScriptOp call at the selected commitment. The
  reader holds the expected 20 bytes and the third stack slot still
  holds the independently computed digest.
* [X86.Verify.SequencePool.KeyHash.pushCommitment](X86/VerifyUnlockPushCommitment.lean)
  copies the selected 20-byte commitment into slot four of the same
  stack. The depth test continues at +723 with the computed digest
  and the selected bytes in separate allocations.
* [X86.Verify.SequencePool.KeyHash.reachEqualVerify](X86/VerifyUnlockEqualEntry.lean)
  follows OP_EQUALVERIFY through the reader, third charge and opcode
  mask to EvalScript +3342. Both operands remain live on the stack.
* [X86.Verify.SequencePool.KeyHash.reachCompare](X86/VerifyUnlockCompare.lean)
  follows the real x86-64 call through `memcmp@plt` to a modeled service
  address. The two arguments are readable, separate 20-byte buffers.
  Every result has zero low 32 bits exactly when the computed
  key hash matches the script commitment. The service has yet to run.
* [X86.Verify.SequencePool.KeyHash.compareCommitment](X86/VerifyUnlockCompared.lean)
  establishes the call ABI, including the direction flag, for that
  request. Every allowed reply reaches EvalScript +17771 with R13B
  set exactly for equality. Both operands and OP_CHECKSIG remain live.
* [X86.Verify.SequencePool.KeyHash.afterOperands](X86/VerifyUnlockAfterOperands.lean)
  follows both linked sized-delete calls through EvalScript +17868.
  These remove the literal and computed digest while preserving R13B,
  the signature, the key, and the unread OP_CHECKSIG.
* [X86.Verify.SequencePool.KeyHash.selectBoolean](X86/VerifyUnlockBoolean.lean)
  follows CMOVE into the spare slot path at EvalScript +17910.
  The fixture supplies the initialized Boolean vectors at their
  linked addresses, with a separate byte for the true value.
* [X86.Verify.SequencePool.KeyHash.selectWithCaller](X86/VerifyUnlockCallerSelect.lean)
  preserves both register save areas, including the locking
  interpreter's +523 return link, through the same selection.
* [X86.Verify.SequencePool.KeyHash.prepareBoolean](X86/VerifyUnlockBooleanAllocated.lean)
  checks the empty route and the matching one-byte request through
  +17955. Only a match reuses the released digest address.
* [X86.Verify.SequencePool.KeyHash.placeBoolean](X86/VerifyUnlockBooleanResult.lean)
  checks the zero- or one-byte copy and both end updates. At
  +18043 the canonical result sits above the signature and key.
* [X86.Verify.SequencePool.KeyHash.failComparison](X86/VerifyUnlockBooleanExit.lean)
  takes a mismatching key hash through the EQUALVERIFY status
  store, reader release and false return to VerifyScript +523.
* [X86.Verify.SequencePool.KeyHash.reject](X86/VerifyUnlockReject.lean)
  proves that a mismatching key hash rejects the same selected spend in
  scriptCheck and the linked Core verifier, with zero flags and status 11.
* [X86.Verify.SequencePool.KeyHash.passComparison](X86/VerifyUnlockPopMatch.lean)
  proves that a matching key hash leaves the original signature and key
  at +723 after popstack, with only OP_CHECKSIG left to read.
* [X86.Verify.SequencePool.KeyHash.reachCheckSig](X86/VerifyUnlockCheckSig.lean)
  consumes the last byte, charges OP_CHECKSIG and reaches +3420 with the
  same two unlocking vectors and caller frame.
* [X86.Verify.SequencePool.KeyHash.reachSigCall](X86/VerifyUnlockSignature.lean)
  follows CHECKSIG to the linked EvalChecksig entry at 0x828f10. The
  two readable vectors in RDI and RSI contain the unlocking signature and
  public key. The checker argument comes from the interpreter frame.
* [X86.Verify.SequencePool.KeyHash.reachBoundSigCall](X86/VerifyUnlockSigReach.lean)
  binds that call to the full 25-byte locking program, execution record,
  zero flags and fixture checker pointer 0x4800. `existsBoundSigCall`
  exhibits a helper entry with no assumptions about runtime replies.
* [X86.Verify.SequencePool.KeyHash.reachSignatureBuilder](X86/VerifyUnlockSigBuilder.lean)
  follows the matched key into the base signature helper. The linked loop copies
  all 25 locking bytes into the inline script at frame offset 48. The next call
  passes the blank script at offset 80 and the original signature vector to
  the builder. The public key and checker pointer survive those writes.
  `existsSignatureBuilder` exhibits a run through that call.
* [X86.Verify.SequencePool.KeyHash.reachSignatureInsert](X86/VerifyUnlockSigFirst.lean)
  follows the signature vector's two bounds through the checked builder.
  The selected byte at the first linked insertion is the head of
  `Script.pushEncoding signature`. The inline destination is empty and
  both original vectors remain live. `existsSignatureInsert` exhibits
  a reached call on every matching input in scope.
* [X86.Verify.SequencePool.KeyHash.reachSignatureMarker](X86/VerifyUnlockSigMarker.lean)
  follows the checked insertion through the resolved zero-byte shift
  and the linked return to the builder. The one-byte inline result is
  the head of the independent push of the entire signature. Both
  original vectors and the 25-byte scriptCode remain intact.
  `existsSignatureMarker` gives a concrete return on each matching input.
* [X86.Verify.SequencePool.KeyHash.reachSignatureHeader](X86/VerifyUnlockSigHeader.lean)
  reaches signature payload setup with the complete canonical header.
  The direct count and the one, two or three bytes at the inline data
  address agree with `Spend.signatureHeader`. Both original vectors
  and the 25-byte locking program survive the checked branches.
  `existsSignatureHeader` gives a concrete path for every matching pair.
* [X86.Verify.SequencePool.KeyHash.reachSignatureCapacity](X86/VerifyUnlockSigSize.lean)
  follows Core’s signature builder to the first payload call. Through
  27 signature bytes it reaches the memmove stub with a zero count.
  Larger pushes call the prevector helper with the complete push length
  plus half that length, rounded down. `existsSignatureCapacity`
  exhibits the selected call for every matching pair.
* [X86.Eval.Signature.fillPayload](X86/EvalSignatureFill.lean) starts
  at +150 with a canonical header and room for the original signature.
  For 1 to 520 bytes, the checked count update and loop leave exactly
  `Script.pushEncoding` in the destination, including the hash type.
  [BuilderSaved.close](X86/VerifyUnlockSigExit.lean) checks the return
  to EvalChecksig +539 given the intact spills, canary and link.
* [X86.Verify.SequencePool.KeyHash.reachSignatureInline](X86/VerifyUnlockSigInlineReach.lean)
  reaches EvalChecksig +539 on a matching key and a 1 to 27-byte
  signature. The builder returns the full `Script.pushEncoding`
  inline with the original stack and 25-byte locking copy intact.
  `existsSignatureInline` supplies a concrete execution.
* [X86.Verify.SequencePool.KeyHash.reachSignatureAllocated](X86/VerifyUnlockSigAllocated.lean)
  follows a matching key and a 28 to 520-byte signature through the
  linked capacity helper and malloc stub. The fixed successful
  response reserves 43 to 784 fresh bytes above the live reader,
  stack slots and both payloads. `existsSignatureAllocated` gives an
  execution through this response.
* [X86.Eval.Signature.resizeTransfer](X86/EvalSignatureRelocate.lean)
  proves that the first byte and the optional final two-byte store
  relocate a one to three-byte header. [Publication](X86/EvalSignaturePublish.lean)
  records the pointer, capacity and biased size. The [epilogue](X86/EvalSignatureResized.lean)
  checks its saved guard and returns to the loaded link.
* [X86.Verify.SequencePool.KeyHash.reachSignatureGrowth](X86/VerifyUnlockSigGrew.lean)
  connects that transfer to the selected signature. The capacity
  helper returns the original header in the new allocation, the
  exact biased count and both restored source bounds. The same
  [return path](X86/VerifyUnlockSigResizeReturn.lean) retains the caller's
  live reads outside the helper frame, script and reservation.
* [X86.Verify.SequencePool.KeyHash.reachSignaturePush](X86/VerifyUnlockSigPushReach.lean)
  takes both storage paths back to the signature helper at +539.
  A signature of 1 to 27 bytes stays inline. For 28 to 520 bytes,
  [the builder](X86/VerifyUnlockSigExternalMove.lean) uses the relocated
  header and the same zero-count move contract. Both paths preserve
  the original signature and public key and return the complete
  `Script.pushEncoding` alongside the copied locking program.
* [X86.Verify.SequencePool.KeyHash.reachFindMeasure](X86/VerifyUnlockFindReach.lean)
  follows the signature helper's call into `FindAndDelete` and its
  first comparison at +49. Both the inline locking script and the
  complete signature push survive the six register saves and guard
  spill. The physical pattern count includes the storage bias exactly
  when the encoding exceeds 28 bytes.
* [X86.cmova32_step](X86/Cmova32.lean) checks the 32-bit register
  CMOVA at +49 in `FindAndDelete`. When the stored length is above
  28 the instruction selects EDX. Otherwise it keeps EAX. Both
  results clear the upper 32 bits of RAX.
* [X86.movdquRip_step](X86/MovdquRip.lean) reads both 64-bit
  halves of an unaligned vector relative to the next instruction.
  The loads at SignatureHash +2148 and +2156 address the two halves
  of the pinned integer one.
* [X86.movdqaStack_step](X86/MovdqaStack.lean) checks the 16-byte
  stack load at +1030. The access and instruction both require
  alignment. The neighboring load at +1036 uses MOVDQU.
* [X86.Verify.SequencePool.KeyHash.reachFindLoop](X86/VerifyUnlockFindScan.lean)
  follows the size check through both aligned clears to the first
  copy iteration. The checked routine enters +149 with both input
  objects intact, zero deletions and two empty result counts.
* [X86.shlCl_step](X86/ShiftCl.lean) checks the register shift
  used for short Go byte comparisons. The masked count selects
  whether to keep the incoming flags or compute a new zero flag.
* [X86.cmpSeparator_step](X86/CmpSeparator.lean) checks the R8B
  comparison at +224 of removeOpcodeRaw. The linked instruction
  needs just one readable byte and preserves registers and memory.
* [X86.cmpByteReg_agrees](X86/CmpByteReg.lean) connects the memory
  comparison at +373 to the earlier immediate-byte flag rule. The
  linked CMP reads one byte through RAX and compares it with CL.
* [X86.Eval.Deletion.retainRange](X86/EvalDeletionRange.lean)
  checks the empty skip and indexed copy for an inline result
  of at most 25 bytes. The surrounding blocks measure the input
  interval, prepare the zero-count move, update both counts and
  rejoin the pattern check at +265.
* [X86.Verify.SequencePool.KeyHash.FindLoop.interval](X86/VerifyUnlockFindInterval.lean)
  appends the exact input interval to the temporary result. The
  [first iteration](X86/VerifyUnlockFindFirst.lean) calls the
  resolved memmove service on an empty interval and reaches the
  comparison at +265 with both input objects intact.
* [X86.Eval.Deletion.compareBytes](X86/EvalDeletionCompared.lean)
  follows the two byte cursors to the first mismatch or full equality.
  The [length tests](X86/EvalDeletionLimit.lean) skip oversized patterns.
  The [match branch](X86/EvalDeletionConsume.lean) counts a 21-byte
  deletion and leaves the final two instructions for the reader.
* [X86.Verify.SequencePool.KeyHash.FindTest.decideAt](X86/VerifyUnlockFindDecision.lean)
  tests the canonical push at any of the five P2PKH token starts
  or at exhaustion. Only a signature equal to the 20-byte key hash
  at offset two advances the cursor and increments the count.
* [X86.Verify.SequencePool.KeyHash.FindReady.invoke](X86/VerifyUnlockFindInvoke.lean)
  calls the linked null-vector reader and checks its RET to +425.
  The [Boolean test](X86/VerifyUnlockFindAgain.lean) selects the
  next copy interval on success or the publication test at exhaustion.
* [X86.Verify.SequencePool.KeyHash.reachFindScan](X86/VerifyUnlockFindScanned.lean)
  takes the matching caller through the whole token scan to +895.
  The [temporary result](X86/VerifyUnlockFindComplete.lean) contains
  the independent deletion bytes. The live count is one exactly
  when the complete signature equals the pushed key hash.
* [X86.Eval.Deletion.publish](X86/EvalDeletionPublish.lean)
  writes the shortened inline script with two overlapping vectors.
  The [readback](X86/EvalDeletionReadback.lean) gives its four live
  bytes and direct count. The [epilogue](X86/EvalDeletionReturn.lean)
  checks the saved guard and returns the actual deletion count.
* [X86.Verify.SequencePool.KeyHash.reachFindReturn](X86/VerifyUnlockFindReturned.lean)
  returns to EvalChecksig at +552 with the actual deletion count
  and the inline bytes of Script.findAndDelete. The matching case
  includes the final zero-count memmove. The caller's six saved
  registers and all reads outside the frame and result survive.
* [X86.Verify.SequencePool.KeyHash.reachEncoding](X86/VerifyUnlockEncoding.lean)
  retires the temporary signature push after FindAndDelete. Only
  signatures longer than 27 bytes call free. The pointer and
  capacity match the earlier allocation. With flags clear, both
  deletion counts reach EvalChecksig +648 with the script intact.
* [X86.Verify.SequencePool.KeyHash.reachCheckedEncodings](X86/VerifyUnlockEncodingPath.lean)
  checks both linked encoding calls with flags clear. Each returns
  one. At EvalChecksig +685 the two original vectors and the inline
  FindAndDelete result remain live. This prefix establishes the
  saved checker address only.
* [X86.Verify.SequencePool.KeyHash.reachCheckerImage](X86/VerifyUnlockCheckerSite.lean)
  binds the saved checker address at +685 to its loaded table
  pointer. The first and offset-48 slots retain the linked
  transaction checker addends. The ECDSA method is mapped.
* [X86.checkerInstructions_decode](X86/CheckerInstructions.lean)
  checks the ECX shift, forward word copy, cache push and comparison
  against tag 4 in the ECDSA method. The copy checks both spans and
  preserves every byte outside its destination.
* [X86.imulR12d_checked](X86/ImulR12d.lean) checks the immediate
  multiplication at Core's output count. The low 32 bits give the
  new R12D and the high half of R12 clears.
* [X86.shrDl7_checked](X86/EvalConsensusShift.lean) checks the
  byte shift at +225 of Core's strict DER test. The instruction puts
  bit seven in DL and preserves the rest of RDX.
* [X86.derMask_checked](X86/EvalPubKeyByteMasks.lean) checks both
  one-byte masks and both accumulator tests in the short INTEGER copies.
  The low-byte masks preserve all 56 upper register bits.
* [X86.callRdx_execute](X86/CallRdx.lean) checks the writer call through
  RDX at fifteen linked offsets. [X86.decodeExact_preserved](X86/Decode.lean)
  retains the restricted answer on every other exact slice.
* [X86.shrEdx19_decode and X86.callR8_execute](X86/BinaryDispatch.lean)
  check both type hash shifts and the three-byte R8 method call.
* [X86.movqStack_execute](X86/MovqStack.lean) and
  [X86.callR11_execute](X86/CallR11.lean) check the encoder's
  eight-byte XMM15 store and deferred call through R11.
* [X86.callRcx_execute](X86/CallRcx.lean) checks the two-byte
  register call at +163 in DoubleHashRaw. It transfers to RCX and
  pushes +165 while preserving flags and all registers except RSP.
* [X86.callTable_execute](X86/CallTable.lean) proves that the
  unprefixed FF 10 at +714 in EvalChecksig reads the target word
  at RAX before pushing the continuation. The checked step requires
  the read and the eight-byte write below RSP.
* [X86.Verify.SequencePool.KeyHash.reachChecker](X86/VerifyUnlockCheckerEntry.lean)
  reaches the linked ECDSA method through the loaded first slot,
  with both input vectors and the script after FindAndDelete.
  The return address is EvalChecksig +716.
* [X86.Eval.Checker.shape](X86/EvalCheckerShape.lean) checks the
  public key tag and length in the linked ECDSA method. Unsupported
  tags and mismatched lengths reach +91. A possible key reaches
  +122 with its measured size.
* [X86.Verify.SequencePool.KeyHash.reachCopiedKey](X86/VerifyUnlockCheckerKey.lean)
  follows the matching shape through the word copy, final byte
  and second tag test. At +167 every byte in the local key comes
  from the second unlocking push. The signature stays in slot zero.
* [X86.Eval.Checker.signatureRequest](X86/EvalCheckerSigRequest.lean)
  uses the measured signature length to call operator new. A one-byte
  copy uses a direct store. Longer copies call the linked memmove stub.
* [X86.Eval.Checker.enterHash](X86/EvalCheckerHashEntry.lean)
  reads the last signature byte at +315, shortens the vector and
  reaches SignatureHash with the checker fields. A represented
  checker supplies the selected transaction, input and amount.
* [X86.Verify.SequencePool.KeyHash.reachLegacyHash](X86/VerifyUnlockLegacyReach.lean)
  carries the supplied transaction through both scripts and the
  checked key and signature copies to SignatureHash. The functional
  check on the shortened vector, local key and full method byte
  agrees with the selected clear-flags Script input in a block
  within the weight limit.
* [X86.Verify.SequencePool.KeyHash.reachLegacyDecision](X86/VerifyUnlockLegacyDecisionReach.lean)
  follows the linked SignatureHash prologue and vector comparisons.
  Only missing-output SINGLE reaches +2143. All other methods and
  available outputs reach +171. Both paths still expose the original
  selection, operands, full method and spent amount.
* [X86.Verify.SequencePool.KeyHash.existsVersion_of_weight](X86/VerifyUnlockWriterWitness.lean)
  reaches the ordinary legacy hash after the first SHA write on a
  matching method-one P2PKH spend. The transaction header supplies the
  four version bytes. The writer retains the selected transaction and
  checker, the locking script, the shorter signature and the saved words.
  [The response proof](X86/VerifyUnlockAllWritten.lean) covers all
  admitted first writes and exhibits one for any scratch contents.
  The count, the rest of the preimage and the digest are subsequent steps.
* [X86.Verify.SequencePool.KeyHash.CompactLive.wide](X86/VerifyUnlockCompactWide.lean)
  extends the checked CompactSize helper to counts through 1,048,576.
  It writes FE and four little-endian bytes in two calls and checks
  the return for both the direct and nested stack locations.
* [X86.Verify.SequencePool.KeyHash.existsCount_of_weight](X86/VerifyUnlockCountWitness.lean)
  follows that same caller to the input loop at `SignatureHash +2130`.
  The [CompactSize helper](X86/VerifyUnlockCompactRun.lean) writes
  one byte below 253. For larger counts through 32768 it writes FD
  followed by two bytes in a separate call. The actual SHA state records
  exactly the version and count. [Both fixtures](X86/VerifyUnlockCountExamples.lean)
  reach this return with the same five-byte prefix.
* [X86.Verify.SequencePool.KeyHash.existsPoint_of_weight](X86/VerifyUnlockPointWitness.lean)
  follows the input loop through its first 36-byte outpoint.
  [Each iteration's two calls](X86/VerifyUnlockInputPoint.lean) use
  the transaction ID and output index from the same input.
  [Both fixtures](X86/VerifyUnlockPointExamples.lean) reach the
  script comparison with 41 bytes buffered and input two still selected.
* [X86.Verify.SequencePool.KeyHash.existsSelectedPoint_of_weight](X86/VerifyUnlockInputSelectedWitness.lean)
  reaches the selected input's script scan. Each
  [earlier record](X86/VerifyUnlockInputOther.lean) contributes its
  outpoint, one zero byte and the original four-byte sequence.
  [Both examples](X86/VerifyUnlockInputSelectedExamples.lean)
  reach input two with 123 bytes buffered.
* [X86.Verify.SequencePool.KeyHash.existsInputs_of_weight](X86/VerifyUnlockInputsWitness.lean)
  follows both checked passes over the selected script and all
  remaining unselected inputs. At the first output branch,
  [both examples](X86/VerifyUnlockInputsExamples.lean) have the
  same 153 bytes of their signing preimage buffered.
* [X86.Verify.SequencePool.KeyHash.existsOutputCount_of_weight](X86/VerifyUnlockOutputCountWitness.lean)
  recovers the output count from the original 40-byte rows, follows
  the linked CompactSize call and returns to `SignatureHash +1929`.
  The receiver contains the exact signing prefix through this count.
* [X86.Verify.SequencePool.KeyHash.existsOutputs_of_weight](X86/VerifyUnlockOutputsWritten.lean)
  follows every original SIGHASH_ALL output to `SignatureHash +981`.
  The checked writer has buffered the full preimage except for its
  final eight bytes, the lock time and method.
* [X86.Verify.SequencePool.KeyHash.existsTrailer_of_weight](X86/VerifyUnlockTrailerWitness.lean)
  follows the lock-time and method calls to `SignatureHash +1045`.
  The receiver contains the complete independent signing preimage.
* [StrictRequest.successFor](X86/VerifyUnlockStrictParsed.lean)
  restores the x86-64 caller with the retained compact signature
  after the direct or reset call.
* [Strict DER on x86-64](X86/VerifyUnlockStrictAll.lean) covers
  the public checker on ordinary method one and
  [missing-output SINGLE](X86/VerifyUnlockStrictSingle.lean)
  with a matching parsed key and any strictly encoded scalar pair.
  The [four rejection examples](X86/VerifyUnlockStrictExamples.lean)
  exercise zero, the group order and oversized fields.
* [Restored x86-64 returns](X86/VerifyUnlockTinyWitness.lean)
  give concrete status and register witnesses for short-form and
  strict signatures on each supported hash route.
* [All fitting x86-64 DER fields](X86/VerifyUnlockTinyPublic.lean)
  give the public Script verdict for one to 32 significant bytes per
  integer on both hash paths. [Strict DER](X86/VerifyUnlockTinyStrict.lean)
  and a successful signature parse supply the field bounds directly.
* [The x86-64 short-form DER paths](X86/VerifyUnlockShortWide.lean)
  cover two significant integers of eight through 32 bytes with
  independent counts of leading zeros. Both the ordinary method-one
  and missing-output SINGLE returns agree with the Script verdict.
* [X86.Verify.SequencePool.KeyHash.rejectAll_of_weight](X86/VerifyUnlockAllRejected.lean)
  proves the ordinary method-one P2PKH public rejection for either
  a failed SEC1 key parse or an empty shortened signature. The caller
  receives zero in RAX and status two for every writer scratch family.
* [X86.Verify.SequencePool.KeyHash.reachPublicAll_of_weight](X86/VerifyUnlockAllPublic.lean)
  carries ordinary method-one P2PKH from the matched comparison
  through hashing and verification to the original public caller.
  The measured return reports the independent clear-flags Script
  verdict for a parsed key and two in-range, full-width scalars
  with nonzero first bytes.
* [DigestWrites.saved](X86/VerifyUnlockDigestLeave.lean) restores
  the caller's saved words for every signing mode. The [same frame](X86/VerifyUnlockDigestChanges.lean)
  preserves the key and shortened signature.
* [DigestEntry.transfer](X86/VerifyUnlockDigestTransfer.lean)
  uses the checked Finalize call and the original receiver. The
  loaded writer and reset images supply the same service sequence
  without requiring a particular signing method.
* [X86.Verify.SequencePool.KeyHash.existsLegacyAll_of_weight](X86/VerifyUnlockLegacyAllReach.lean)
  follows the double SHA through the ordinary signature hash return.
  The digest in RAX and both restored operands yield the independent
  clear-flags Script test at the original checker continuation.
* [X86.Verify.SequencePool.KeyHash.existsLegacySingle_of_weight](X86/VerifyUnlockLegacySingleReach.lean)
  follows the missing-output SINGLE through the linked constant
  loads, stores, guard comparison, register restores and return.
  At checker +393 the bytes addressed by RAX give the special digest.
  The expected ECDSA test reads these bytes and the restored operands
  and agrees with Script for this selected input.
* [X86.Verify.SequencePool.KeyHash.existsFailedPublic_of_weight](X86/VerifyUnlockParserReach.lean)
  continues from checker +393 to the linked public key verifier.
  For a key with the right length and tag that fails SEC1 parsing,
  every admissible key parser response returns zero at checker +432.
  The parser is a crypto contract.
* [X86.Verify.SequencePool.KeyHash.existsEmptyPublic_of_weight](X86/VerifyUnlockDerReach.lean)
  proves the same return and Script rejection for a missing-output
  SINGLE whose signature shortens to the empty vector. A key that
  passes SEC1 reaches the linked lax DER parser. Its compact initializer
  has a separate contract restricted to 64 zero bytes.
* [X86.Verify.SequencePool.KeyHash.rejectSingle_of_weight](X86/VerifyUnlockDisposeReach.lean)
  proves a public rejection for a matching P2PKH key with a recognized
  shape, clear flags and no output at the SINGLE index when the key
  fails SEC1 or the signature contains only its method byte. The
  checker releases the full allocation. CHECKSIG consumes the two
  inputs and publishes false. VerifyScript returns zero and error 2.
* [X86.Verify.SequencePool.KeyHash.reachParsedPair_of_weight](X86/VerifyUnlockDerSigned.lean)
  follows the same missing-output SINGLE case when SEC1 succeeds and
  the shortened signature has two 32-byte integers without leading zeros.
  Both values must fit the scalar range. The checked DER parser copies
  the two fields, calls the compact parser with those 64 bytes and returns
  one to the verifier. The key and signature objects remain in the two
  local slots for every admitted parser reply.
* [X86.Verify.SequencePool.KeyHash.reachVerifiedPair_of_weight](X86/VerifyUnlockSecpSigned.lean)
  follows the successful parse through in-place normalization and ECDSA
  verification. The checked verifier returns the same one-byte result
  as the independent Script rule to the checker. This includes a signed
  example with a true result.
* [X86.Verify.SequencePool.KeyHash.signedChecker](X86/VerifyUnlockResultSigned.lean)
  follows the true verifier byte through deletion of the signature copy,
  the checker return and the CHECKSIG helper return. EvalScript resumes
  with a successful helper status and a separate true result byte. The
  interpreter still owns both stack items.
* [X86.Verify.SequencePool.KeyHash.reachPublicPair_of_weight](X86/VerifyUnlockPairReach.lean)
  proves that Core returns the independent Script verdict for a missing
  SINGLE output, a matching parsable key and two in-range 32-byte scalars
  with nonzero first bytes. The checked return includes deletion of the
  final stack. The [two examples](X86/VerifyUnlockPairExamples.lean)
  cover a valid signature and a parsed signature that fails verification.
  The ordinary digest path remains open.
* [X86.Verify.SequencePool.KeyHash.rejectKeyShape](X86/VerifyUnlockCheckerReject.lean)
  proves that a matching key hash with an inconsistent key
  tag or length gives an independent parse failure and an
  actual false return to EvalChecksig +716.
* [X86.Verify.SequencePool.KeyHash.rejectKeyShapeOutput](X86/VerifyUnlockCheckerDone.lean)
  follows the false result through EvalChecksig and proves the
  checked return to EvalScript +13704 with a zero signature byte,
  both original input vectors and a successful helper status.
* [X86.Verify.SequencePool.KeyHash.CheckerExit.consume](X86/VerifyUnlockCheckerEmpty.lean)
  checks the two sized deletes after the signature helper returns,
  leaving four available slots in the original array, both caller
  frames and the false result at EvalScript +13830.
* [X86.Verify.SequencePool.KeyHash.rejectKeyStack](X86/VerifyUnlockCheckerStack.lean)
  checks that the linked CHECKSIG publishes one empty stack item
  for a matching public key with a bad tag or length. The measured
  depth, final cursor and reader survive at EvalScript +723.
* [X86.Verify.SequencePool.KeyHash.rejectKeyEval](X86/VerifyUnlockCheckerEval.lean)
  follows the matching malformed key through release of the reader
  and the locking interpreter RET. VerifyScript receives a successful
  execution status and a single false item at +523.
* [X86.Verify.SequencePool.KeyHash.rejectBadShape](X86/VerifyUnlockCheckerVerdict.lean)
  proves that Script and the checked x86-64 Core verifier both
  reject the same flags-clear P2PKH spend when the pushed key
  matches the commitment but has a bad tag or length. The verifier
  releases all four slots and returns false with error 2.
* [X86.Verify.returns_zero](X86/VerifyZeroSpend.lean) proves the
  selected input's rejection from verifier entry with an empty
  scriptSig and OP_0. SIGPUSHONLY and MINIMALDATA are off. The
  result is independent of the witness.
  [returns_zeroNops](X86/VerifyZeroNops.lean) permits up to 201
  OP_NOPs after OP_0. The verifier releases the single allocated
  item and returns false with status 2 if requested.
* [X86.Verify.returns_numberSuffix](X86/VerifyNumberSuffix.lean)
  checks a positive constant and up to 201 following OP_NOPs. The
  verifier tests the original byte, checks the templates and returns
  success or the unexpected witness error after two releases.
* [Verify.returns_zeroOverLimit](X86/VerifyOverZero.lean) and
  [returns_numberOverLimit](X86/VerifyOverNumber.lean) check that
  the 202nd OP_NOP fails before the truth test for both stack
  items. Cleanup preserves status 6 when requested.
* [Eval.Copy.returns_zeroRun and Eval.Numeric.returns_numberRun](X86/EvalItemScripts.lean)
  check the x86-64 Core interpreter from its entry through the
  return for a single constant and up to 9,999 OP_NOPs. The first
  excess operation ends execution with the stack item intact.
* [X86.Verify.retire](X86/VerifyReturn.lean) checks the canary,
  restores the six saved registers and returns the low 32 bits of R12.
* [Verify.reject](X86/VerifyReject.lean) checks the empty stack
  and optional error write. [Verify.finish](X86/VerifyReturn.lean)
  follows cleanup through RET. [X86.Verify.returns_empty](X86/VerifyEmpty.lean)
  proves the linked rejection agrees with `scriptCheck` on a selected
  input with two empty scripts, initialized guards and SIGPUSHONLY off.
* [Spend.agree_empty](Spend/EmptyAgreement.lean) uses all four checked
  returns to prove one common verdict for the selected input. The
  constructors stop with errors. Both verifiers return zero. The
  common verdict is false and equals `scriptCheck`.
* [Spend.agree_zero](Spend/ZeroAgreement.lean) proves all four
  linked returns agree with `scriptCheck` when the selected
  unlocking script is empty and the coin is locked with OP_0.
  Both btcd constructors succeed and Execute returns error 10.
  Both Core calls return false with status two when requested.
* [Spend.agree_zeroNops](Spend/ZeroNopsAgreement.lean) proves
  rejection on all four targets when the same OP_0 is followed
  by one through 201 OP_NOPs. Each checked loop consumes every
  token before testing the false item.
* [Spend.agree_positive](Spend/PositiveAgreement.lean) proves that all
  four linked runs accept the same selected input with empty scriptSig
  and a single OP_1 through OP_16 when witness checking is off or the
  witness is empty. Each entry retains its own machine flag, memory
  and runtime requirements.
* [Spend.scriptCheck_pushSequence](Spend/PushSequence.lean)
  proves the independent verdict for an empty scriptSig and a
  sequence of nonempty data pushes within the byte, element and
  stack limits. The final stack has the payloads in reverse order.
  An empty sequence or a false top item rejects.
* [Spend.PushExample.agree_four_sequence](Spend/SequenceWitness.lean)
  instantiates the general four-way sequence theorem on input zero.
  The checked programs push zero and then one. All four accept.
* [Spend.PushExample.agree_four](Spend/PairWitness.lean) supplies
  every machine entry and runtime response for a two-push spend.
  Both clients on both architectures accept input zero.
* [SequenceFixture.entry](Spend/SequenceFixture.lean) constructs
  the selected input fields for any index within a 16 MiB array.
  [count_of_weight](Spend/SequenceBound.lean) shows the array fits
  every transaction in a block within the weight limit.
* [RV64.EngineWitness.SequenceWit.agrees](RV64/EngineWitnessSequenceWit.lean)
  checks the RV64 constructor with P2SH and WITNESS enabled.
  A nonempty witness rejects before execution, including at
  the first excess depth in `agreesLimit`.
* [RV64.EngineWitness.Sequence.agrees](RV64/EngineWitnessSequence.lean)
  constructs the RV64 btcd run at any selected input in the
  shared layout. [agreesLimit](RV64/EngineWitnessSequenceLimit.lean)
  follows the first excess item through the error return.
* [X86.EngineWitness.SequenceWit.agrees](X86/EngineWitnessSequenceWit.lean)
  checks the x86-64 constructor with P2SH and WITNESS enabled.
  A nonempty witness rejects before execution, including at
  the first excess depth in `agreesLimit`.
* [X86.EngineWitness.Sequence.agrees](X86/EngineWitnessSequence.lean)
  constructs the x86-64 btcd run at any selected input in the
  shared layout. [agreesLimit](X86/EngineWitnessSequenceLimit.lean)
  follows the first excess item through the error return.
* [SailCheck.agree_split_of_weight](../../../Verification/ISA/SailVerifySplitJoint.lean)
  gives both RV64 Sail paths and all four returns when each script
  pushes one nonempty item with flags clear. The locking item decides.
* [SailCheck.agree_joint_of_weight](../../../Verification/ISA/SailVerifySequenceJoint.lean)
  supplies both RV64 Sail paths together with the four checked
  runs for the same zero-flag push spend, including the depth error.
* [SailCheck.SequenceFixture.agree_of_weight](../../../Verification/ISA/SailExecuteSequence.lean)
  checks the RV64 constructor and Execute against Sail on this
  same input. The caller supplies four concrete allocations and
  the reached Go conversions.
* [SequenceBoundary.capacity, excess and negativeZero](Spend/SequenceBoundary.lean)
  instantiate all four binaries on input two of three, including
  the exact script and element size limits and the first depth error.
* [SequenceWitnessFields.agree_four_of_weight](Spend/SequenceWitnessFour.lean)
  checks the same push domain with P2SH and WITNESS enabled.
  A nonempty witness rejects even when the top item is true.
* [SequenceFixture.agree_four_of_weight](Spend/SequenceFour.lean)
  constructs all four checked runs from the selected spend.
  It covers 1 to 1,001 nonempty locking pushes with an empty
  scriptSig and all flags clear. The same independent verdict
  applies to all four returns, including the first depth error.
* [SequenceWitnessFields.observed](Spend/SequenceWitnessFields.lean)
  reads the selected witness count in the common btcd layout.
  [count_of_weight](Spend/SequenceWitnessBound.lean) derives its
  signed word bound from the encoded transaction size.
* [SplitFixture.agree_four_of_weight](Spend/SplitFour.lean)
  checks all four returns with one push per script. The
  [two closed spends](Spend/SplitBoundary.lean) select the final
  input of three and give the two payloads opposite truth values.
* [SplitFixture.entryIn](Spend/TxInstalled.lean) recovers the selected
  constructor fields in either the original memory or a caller with
  additional transaction data between the installed segments.
* [Segment.Installed.subset](Spend/TxSubset.lean) keeps the same
  selected fields and scripts when the fixture adds linked images.
* [TxCopy.outputWrites_byte](Spend/TxCopyOutputMemory.lean) proves
  that writing amount, length, capacity and then the script pointer
  reproduces every byte of a transaction output record.
* [TxCopy.body_signing](Spend/TxCopyBody.lean) recovers the modified
  signing transaction from both edited tables and the two four-byte
  fields. Encoding that transaction and the saved method gives the
  legacy preimage outside the SINGLE exception.
* [SerializerWord.read64](SerializerAmount.lean) recovers the
  little-endian amount from eight bytes at any address.
* [TxCopy.OutputPass.indexed](Spend/TxCopyOutputIndexed.lean)
  identifies the row behind each active output slot. Only blank
  rows have their original script address replaced with nil.
* [TxCopy.InputPass.indexed](Spend/TxCopyIndexed.lean) identifies
  the original row addressed by each effective signing input. The
  hash, index, script length, payload and sequence come from that row.
* [TxCopy.InputPass.keyHash](Spend/TxCopySigning.lean) recovers the
  counted signing inputs from the copied table after the script and
  sequence writes. Each slot keeps its outpoint, including when
  multiple source records are identical.
* [LegacyInputs.keyHash_inputs](Spend/LegacyInputBytes.lean)
  encodes the selected script, the empty scripts at all other positions
  and the sequence updates in the original input order. The result
  agrees with the legacy digest's input bytes in every hash mode.
* [ScriptCrypto.verify_agrees](Spend/ScriptCrypto.lean) relates three
  received slices to the verifier's independent ECDSA check.
* [LegacyVerifier.At.after](Spend/LegacyVerifierFrame.lean) preserves
  the legacy signing arguments across a disjoint frame when the engine
  retains the same transaction and nested data.
* [TxRead.readBody](Spend/TxRead.lean) reads the stripped transaction
  from the Go header and both pointer tables.
  [LegacyVerifier.At.agrees](Spend/LegacyVerifier.lean) relates the
  receiver's script, signature, key and hash type to the legacy
  signature digest and the independent Script verdict for a matching
  key hash under clear flags.
* [Core.CallerMemory](Core/CallerMemory.lean) supplies the initial
  bytes outside the fixed loader segments. The default supplies zero.
  [SequenceScript.readSizeWith and scriptWith](Core/SequenceScript.lean)
  recover the listed length and script for every caller image.
* [Core.Legacy.fields_of_weight](Core/LegacyImage.lean)
  recovers the checker arguments and the transaction's legacy fields
  from preserved caller bytes. Both targets use the same layout.
* [Core.Legacy.inputPrefix_take](Core/LegacyCount.lean) identifies the
  transaction version and CompactSize input count at the head of the
  independent preimage. `records_take` extends that equality through
  every completed input of the ordinary P2PKH projection.
* [Core.Legacy.outputBounds](Core/LegacyOutputBytes.lean) separates each
  40-byte output record from its script allocation. The eight-byte
  amount copy and the original script slice give the exact wire bytes.
* [Core.Legacy.recordPoint_take](Core/LegacyRecordPoint.lean) identifies
  the signing prefixes after each transaction ID and output number in
  method one. [InputAt.txid](Core/LegacyOutpoint.lean) and the scalar
  copy lemmas give the corresponding bytes from each Core record.
* [KeyHash.IndexedScan.complete](X86/VerifyUnlockScanWalk.lean)
  proves both x86-64 script traversals with distinct original and
  effective input indices. The earlier scan uses equal indices.
* [Regular](X86/VerifyUnlockLaxRegular.lean) and
  [missing-output SINGLE](X86/VerifyUnlockLaxSingle.lean)
  connect x86-64 lax DER, a parsed matching key and the observed
  digest to the selected Script result for every signing method.
  Each return restores the caller and reports status zero or two.
* [KeyHash.LegacyHashReturn.parseLaxFields](X86/VerifyUnlockLaxTrace.lean)
  checks the x86-64 compact calls on each valid lax layout.
  [The verifier](X86/VerifyUnlockLaxResult.lean) agrees with the
  independent test on the supplied signature and digest.
* [PubKey.laxFill](X86/EvalPubKeyLaxFill.lean) follows both x86-64
  scalar scans, including wholly empty fields. Fitting fields occupy
  the two initialized slots. A separate [call check](X86/EvalPubKeyLaxCall.lean)
  covers the two direct continuations.
* [Regular](X86/VerifyUnlockLaxRejectRegular.lean) and
  [missing-output SINGLE](X86/VerifyUnlockLaxRejectSingle.lean)
  reject malformed signatures on x86-64. The original caller
  receives zero with status two for the selected spend.
* [PubKey.pairedHeaders and rejectHeaders](X86/EvalPubKeyLaxHeaders.lean)
  prove both x86-64 field locations at +271 for a lax syntax layout
  and the zero result at +416 when the independent parser fails.
* [PubKey.laxInteger](X86/EvalPubKeyLaxInteger.lean) proves that
  either x86-64 INTEGER reader reaches its measured content and
  suffix or the failure epilogue as specified by `Der.readInteger`.
* [PubKey.lengthParsed](X86/EvalPubKeyLaxLengthParsed.lean)
  checks both x86-64 long INTEGER length scans. After leading
  zeros, at most three digits feed the big-endian fold. Oversized
  lengths or truncated payloads reach the failure epilogue.
* [Consensus.signatureFlags](X86/EvalConsensusGate.lean) checks
  the actual Core verification masks on x86-64. The DERSIG bit
  selects a call on the complete nonempty signature range. The
  [false branch](X86/EvalConsensusAfter.lean) writes error 23.

* [Strict.lastSign](X86/EvalStrictRight.lean) checks the last
  x86-64 signature sign and padding tests. The [first sign](X86/EvalStrictLeft.lean),
  [lengths](X86/EvalStrictCounts.lean) and [guarded return](X86/EvalStrictReturn.lean)
  cover the other branches on a measured signature.

* [Encoding.signatureSaveStatus](X86/EvalEncodingSave.lean)
  proves that the six saves preserve the error pointer alongside
  the signature vector and flags at +18.
* [Strict.predicate](X86/EvalStrictPredicate.lean) proves that
  x86-64 IsValidSignatureEncoding returns the independent BIP66
  decision for any measured signature push of at most 520 bytes.
  The checked RET follows the saved link after the guard check.

* [EncodingInput.signatureReturn](X86/VerifyUnlockFlagSignature.lean)
  checks the x86-64 signature encoding call from CHECKSIG +648.
  With both stack items and consensus flags supplied, the measured
  +662 return gives the independent encoding result, including
  error 23 for a failed DER test.

* [EncodingInput.checkBoth](X86/VerifyUnlockFlagChecked.lean)
  checks both x86-64 encoding outcomes from CHECKSIG +648.
  The independent signature error reaches interpreter cleanup
  with status 23. Success returns from the key test at +685.

* [EncodingInput.checkOrReturn](X86/VerifyUnlockFlagEither.lean)
  checks the x86-64 reader release and the interpreter return
  with status 23 on the DER failure arm. A successful encoding
  reaches the next CHECKSIG block at +685.

* [flagMemory.entry](X86/VerifyUnlockFlagCaller.lean)
  preserves the two x86-64 script arguments, checker and transaction
  when the loader installs the witness header. `flagMemory.arguments`
  relates the witness cursors to the empty test.
  [flagMemory.strict](X86/VerifyUnlockFlagLoader.lean) establishes
  the executable mapping for the strict DER helper.

* [flagMemory.unlock](X86/VerifyUnlockFlagUnlock.lean)
  reaches the first checked interpreter return with the original
  signature and key slots for every x86-64 consensus flag word.

* [flagMemory.select](X86/VerifyUnlockFlagSelect.lean)
  follows the saved P2SH bit to the 48-byte backup allocation
  request or the direct +408 continuation with both live operands.

* [flagMemory.allocate](X86/VerifyUnlockFlagAllocate.lean)
  reaches the header and signature allocation replies on disjoint
  slots under the enabled P2SH branch.

* [flagMemory.join](X86/VerifyUnlockFlagBackupEither.lean)
  takes both x86-64 P2SH branches to VerifyScript +408 with the
  original two pushes. A set bit saves a separate copy of each
  item. A clear bit leaves the backup empty.

* [Backup.stackHash](X86/VerifyUnlockFlagBackupHashComplete.lean)
  follows the same caller through OP_DUP and OP_HASH160. The active
  stack holds the signature, key and HASH160 of the key, disjoint
  from the saved stack.

* [Backup.pushCommitment](X86/VerifyUnlockFlagBackupCommitmentPath.lean)
  reads the 20-byte P2PKH commitment into the fourth slot and
  preserves the caller's flags, witness pointer and backup.

* [Backup.compareCommitment](X86/VerifyUnlockFlagBackupComparePath.lean)
  proves that R13B at EvalScript +17868 records whether the key
  hash matches the commitment for every admissible memcmp reply.
  Both operands have been released. OP_CHECKSIG remains unread.

* [Backup.verifyCommitment](X86/VerifyUnlockFlagBackupVerifyPath.lean)
  follows OP_EQUALVERIFY on Core x86-64 for both P2SH settings.
  A mismatch releases the reader and returns zero to VerifyScript
  +523 with error 11. A match pops the true byte and calls
  EvalChecksig with the original checker and consensus flag word.
  [Backup.existsVerifiedCommitment](X86/VerifyUnlockFlagBackupVerifyWitness.lean)
  supplies an execution of the selected branch.

* [Backup.rejectCommitment](X86/VerifySavedPairMismatch.lean)
  proves public rejection on Core x86-64 for a mismatching key
  hash under every consensus flag word. It selects both scripts
  and witness emptiness for the same input as Script. The verifier
  releases the optional saved pair, releases the active pair and
  returns zero with status 11 at `0x5000`.
  [Backup.existsRejectedCommitment](X86/VerifySavedPairWitness.lean)
  proves that this return exists.

* [Backup.rejectCommitment_of_weight](X86/VerifySavedPairWeight.lean)
  installs the selected transaction and spent amount in that same
  invocation. Reading the two Script objects and the checker
  recovers both scripts, the input index, amount and transaction body.
  `Backup.existsRejectedCommitment_of_weight` extracts a public
  return from the comparison onward. The universal theorem links
  the path to the loaded caller.

* [Backup.reachHeader](X86/VerifySavedPairHeaderRoute.lean)
  follows a matching hash through the flagged EvalChecksig prologue
  and the three push header encodings. The exact capacity check
  chooses inline storage through 27 signature bytes and growth
  above that bound. `Backup.existsHeader` extracts a witness for
  the part of the path starting at the comparison.

* [Backup.reachPush](X86/VerifySavedPairPushRoute.lean)
  carries either capacity branch through the builder's checked RET
  to EvalChecksig +539. The result contains the canonical push
  of the original signature, including its hash type, and R13
  holds the original flags. `Backup.existsPush` supplies a witness.

* [Backup.reachEncoding](X86/VerifySavedPairEncodingRoute.lean)
  checks the deletion walk and the measured encoding branches on
  the original flagged call. With DERSIG set and a non-strict body,
  the interpreter returns to VerifyScript +523 with status 23.
  Otherwise the key encoding call succeeds at EvalChecksig +685.
  `Backup.existsEncoding` gives an execution at the selected endpoint.

* [Backup.rejectDer_of_weight](X86/VerifySavedPairDerWeight.lean)
  proves Script and the loaded verifier reject the same matching
  P2PKH input when DERSIG is set and the signature body is malformed.
  `Backup.existsRejectedDer_of_weight` gives the return from comparison.
  `Backup.existsReachedDer_of_weight` connects that return to the loaded
  caller. The same execution restores the saved registers and returns to
  0x5000 with RAX zero and status 23.

* [Backup.reachMethod](X86/VerifySavedPairMethodRoute.lean)
  follows both encoding checks to the loaded ECDSA method. With a
  matching commitment and the selected DER rule satisfied, the
  original public key supplies the length and tag.
  [Backup.existsRejectedMethod](X86/VerifySavedPairMethodReturn.lean)
  gives a concrete false method return at EvalChecksig +716 for
  malformed key shapes, with the caller's flag word restored.

* [Backup.existsSignatureHash_of_weight](X86/VerifySavedPairMethodHashWeight.lean)
  follows the same loaded P2PKH caller through the key comparison
  and both encoding checks to SignatureHash. The checker receives
  the selected transaction, input and amount. Reading its arguments,
  saved flags and witness cursors gives the expected Script verdict.
  This statement ends at the hash entry.

* [Backup.existsMethodOne_of_weight](X86/VerifySavedPairMethodOneWeight.lean)
  follows the same input through the linked signing decision.
  A missing-output SINGLE returns the constant digest to the checker
  at +393 and preserves the original caller and optional P2SH copy.
  The expected test on the actual returned bytes agrees with Script.

* [Backup.existsMethodCount_of_weight](X86/VerifySavedPairMethodCountWeight.lean)
  follows every other signing method through the writer constructor,
  version write and CompactSize input count. For any scratch memories
  the same caller reaches the loop with the exact signing prefix,
  original flags and optional P2SH backup.

* [Backup.existsMethodRegular_of_weight](X86/VerifySavedPairMethodRegularWeight.lean)
  follows a regular signing request through the complete input and
  output loops and the linked digest return. The writer contains the
  independent preimage, and the restored checker reads its digest
  through the actual returned pointer. The expected test, including
  the saved witness condition, agrees with Script.

* [Backup.existsKeyParser_of_weight](X86/VerifySavedPairMethodKeyWeight.lean)
  reads the method from the signature, follows either digest path
  and enters the SEC1 service with the original key. A parse failure
  returns zero to the checker. Success starts the linked DER routine
  with the method byte removed.

* [Backup.existsVerifier_of_weight](X86/VerifySavedPairMethodVerifyWeight.lean)
  follows a parsed key and two unpadded, in-range 32-byte fields
  through the five verifier services. The actual verification call
  reads this input's signing digest. The Boolean returned at +432,
  with the saved witness condition, agrees with flagged Script.

* [Backup.existsVerifiedReturn_of_weight](X86/VerifySavedPairMethodPublicWeight.lean)
  takes that same parsed pair from the checker back to the public x86-64
  `VerifyScript` return. A false item reports EVAL_FALSE (2). For a true
  item, the two template checks can rule out P2SH and witness programs
  using the length and OP_DUP. An unexpected witness then reports 42.
  Otherwise the verifier accepts with status zero. Each path releases
  the saved copy if present and the original four-slot allocation.

* [Backup.existsSignatureReturn_of_weight](X86/VerifySavedPairMethodLaxPublic.lean)
  follows either parser rejection or the measured lax fields to the
  public x86-64 return. The key must match the commitment and have
  the length its tag requires. With DERSIG enabled, the signature
  must pass the earlier encoding check. The proof covers arbitrary
  field lengths and padding, scalar resets and both digest branches.
  The caller receives the flagged Script verdict and its exact status.

* [Backup.existsPairReturn_of_weight](X86/VerifySavedPairShapePublic.lean)
  follows the selected two nonempty pushes from the loaded Core x86-64
  caller to the public return. A hash mismatch reports 11. A malformed
  signature with DERSIG enabled reports 23 after a match. A wrong key
  shape or failed signature test reports 2. A successful test reports
  42 for an unexpected witness and zero otherwise. RAX gives the
  flagged Script decision on the same input. The proof keeps the
  block weight bound, the witness-implies-P2SH flag constraint and
  the existing service contracts.

* [Backup.BadMethod.leave](X86/VerifySavedPairMethodExit.lean)
  carries a false checker return through EvalChecksig +716. The
  helper restores the interpreter at +13704 with a zero result
  byte. After both operand releases and the stack limit check,
  [Backup.FalseItem.exit](X86/VerifySavedPairMethodEval.lean)
  returns to VerifyScript +523 with status zero and one empty item.

* [KeyHash.zeroIsolated_badX86](X86/VerifyUnlockRegularExamples.lean)
  checks the x86-64 public rejection of an isolated SINGLE signature
  with a zero first scalar, alongside two empty DER examples for
  NONE and present-output SINGLE.
* [KeyHash.rejectRegular_of_weight](X86/VerifyUnlockRegularRejected.lean)
  follows x86-64 regular signing through a failed key parse or an
  empty DER body. Each scratch choice has a public witness with
  result zero, status two and restored registers.
* [KeyHash.reachFieldsRegular_of_weight](X86/VerifyUnlockStrictRegular.lean)
  proves that every regular signing method and matching parsed key
  with a strict DER pair returns the Script result on x86-64.
  `existsEncodedRegular_of_weight` gives a public witness for each
  scratch choice.
* [KeyHash.reachLegacyRegular_of_weight](X86/VerifyUnlockModeDigestReach.lean)
  follows the two Finalize calls and the original x86-64 hash return.
  Each regular signing method gives the independent digest in the
  original checker's buffer.
* [KeyHash.reachModeMessage_of_weight](X86/VerifyUnlockModeMessageReach.lean)
  reaches the first x86-64 Finalize setup with the complete preimage.
  [Examples](X86/VerifyUnlockModeMessageExamples.lean) cover a selected
  input alone, NONE and present SINGLE.
* [KeyHash.reachModeOutputs_of_weight](X86/VerifyUnlockModeOutputsReach.lean)
  writes the effective vector through the x86-64 lock-time entry.
  [Two examples](X86/VerifyUnlockModeOutputsExamples.lean) omit the
  output rows for NONE or substitute two leading blanks for SINGLE.
* [KeyHash.reachModeAmount_of_weight](X86/VerifyUnlockModeOutputFirst.lean)
  reaches lock time for an empty effective vector and otherwise
  checks the first original or blank amount through the x86-64 writer.
* [KeyHash.reachModeOutputCount_of_weight](X86/VerifyUnlockModeOutputCountReach.lean)
  checks the linked x86-64 count call after all effective inputs.
  The [NONE and SINGLE examples](X86/VerifyUnlockModeOutputCountExamples.lean)
  reach the two distinct returns with 154-byte signing prefixes.
* [KeyHash.reachModeInputs_of_weight](X86/VerifyUnlockModeInputsReach.lean)
  checks all x86-64 input writes for every regular signing method.
  The [NONE example](X86/VerifyUnlockModeInputsExample.lean) reaches
  the output branch after two cleared sequence words and one preserved word.
* [KeyHash.reachModeIsolated_of_weight](X86/VerifyUnlockModeIsolated.lean)
  reaches the x86-64 output test with the full ANYONECANPAY input prefix.
  The [0x81 example](X86/VerifyUnlockModeIsolatedExample.lean) consumes
  the third input at position zero and checks the first 71 bytes.
* [KeyHash.reachModePoint_of_weight](X86/VerifyUnlockModePointReach.lean)
  writes the first effective outpoint for each regular signing method.
  The [0x81 example](X86/VerifyUnlockModePointExample.lean) records
  37 and 41 bytes from the original third input at effective position zero.
* [KeyHash.reachModeCount_of_weight](X86/VerifyUnlockModeCountReach.lean)
  reaches the selected CompactSize return. The
  [witness](X86/VerifyUnlockModeCountWitness.lean) includes both
  helper scratch choices and the earlier version response.
* [KeyHash.reachModeVersion_of_weight](X86/VerifyUnlockModeReach.lean)
  reaches Core's first x86-64 writer return under every regular
  legacy method. The selected transaction supplies all four bytes.
* [LegacyHash.modeSetup](X86/EvalLegacyModeSetup.lean) derives the
  mode and ANYONECANPAY flag from the two saved words. The checked
  [isolated count](X86/EvalLegacyIsolatedCount.lean) passes one and
  [the loop entry](X86/EvalLegacyIsolatedStart.lean) uses the original
  104-byte input stride.
* [Core.Legacy.record_step](Core/LegacyInputModes.lean) selects the
  original outpoint, script and sequence at each effective input.
  [The prefix length](Core/LegacyInputProgress.lean) counts the
  selected script once under every regular signing mode.
* [Core.Legacy.records_length](Core/LegacyRecordLength.lean)
  counts the method-one input bytes. Every record contributes
  41 bytes. The selected record adds the processed script length.
* [Core.Legacy.outputs_take](Core/LegacyOutputStream.lean) identifies
  the signing prefix at every SIGHASH_ALL output. Lock time and the
  method word complete the preimage after the final script.
* [Core.Legacy.output_step](Core/LegacyOutputModes.lean) selects the
  amount and script at every effective position. The [prefix and
  trailer](Core/LegacyOutputProgress.lean) agree with the independent
  preimage for each regular method, including ANYONECANPAY.
* [Core.Legacy.HeaderAt.finish](Core/LegacyTrailer.lean) proves
  the two four-byte SHA arguments complete the signing preimage
  when they hold the transaction lock time and method one.
* [Core.Legacy.Readback.readBody](Core/LegacyReadback.lean) reconstructs
  the complete stripped transaction from Core's two vector headers and
  records. The [two functional readers](Core/LegacyEncodedAgreement.lean)
  give the same legacy P2PKH signature test when they represent the
  same input, operands and processed program.
* [KeyHashLegacyCallers.both_of_weight](Spend/KeyHashLegacyCallers.lean)
  loads a selected two-push input and P2PKH spent output on both Core
  targets. The [RV64](RV64/VerifyLegacyLoader.lean) and
  [x86-64](X86/VerifyLegacyLoader.lean) registers read the same legacy
  transaction and their respective ECDSA method addresses at entry.
* [LegacyHashExample.noOutputs_message](Spend/LegacyHashNone.lean)
  counts 162 bytes for SIGHASH_NONE. The first two input sequences
  become zero and the selected one stays maximal.
* [LegacyHashExample.zeroIsolated_message](Spend/LegacyHashIsolated.lean)
  isolates input two, includes two blanks and the corresponding output
  and retains method 0x83 in a 108-byte message. The signature uses
  strict DER but has a zero first scalar.
* [LegacyHashExample.present_message](Spend/LegacyHashPresent.lean)
  counts 190 bytes for in-range SINGLE. Two blank outputs precede
  the selected 64-bit amount and one-byte locking script.
* [LegacyHashExample](Spend/LegacyHashExample.lean) gives both Core
  targets the same two P2PKH inputs. A singleton signature ends in
  0x83 with no corresponding output. A 520-byte signature ends in
  0x81 and selects an ordinary preimage. Both select the third input
  and a spent amount wider than 32 bits.
* [LegacyHashExample.parsedSingleton](Spend/LegacyHashParsedKey.lean)
  pairs the singleton 0x83 signature with the uncompressed generator.
  The independent SEC1 parser reconstructs that point, so a key
  parse failure cannot explain rejection of the empty signature.
* [TxFixture.bodyAt](Spend/TxBodyAt.lean) recovers every record and
  script byte of a stripped transaction in either btcd caller layout.
  [BodyAt.moved](Spend/TxView.lean) transfers this view to a copy
  of the eight header words in the same memory.
* [SplitFixture.entryWith](Spend/TxFixture.lean) lets callers supply
  transaction memory outside the [listed segments](Spend/TxOverlay.lean).
  Both scripts and the selected input header retain their original bytes.
* [SplitFixture.agree_of_weight](Spend/SplitSpends.lean) supplies
  both btcd callers for one complete push of 1 to 520 bytes in each
  script. The [selected input](Spend/SplitFixture.lean) supplies
  the scriptSig bytes. With all flags off, both returns agree with
  `scriptCheck` on the truth of the spent output's locking payload.
* [SequenceFixture.agree_of_weight](Spend/SequenceSpends.lean)
  supplies both btcd entries for any selected input of a transaction
  in a block within the weight limit. With all verification flags off,
  it covers an empty scriptSig and 1 to 1,001 nonempty locking pushes
  within the byte and element limits.
* [Spend.PushExample.agree](Spend/PushWitness.lean) supplies both btcd
  machine states and proves that pushing zero then one accepts input zero.
  The two `EngineWitness.Push.slots` theorems read both stack entries.
* [Spend.agree_btcdPushLimit](Spend/PushLimitBtcd.lean) proves both
  btcd paths reject on push 1,001, as `scriptCheck` does.
* [Spend.agree_btcdPushSequence](Spend/PushSequenceBtcd.lean)
  proves that both btcd pins agree with Script on a sequence
  of nonempty data pushes and an empty unlocking script.
* [Spend.agree_pushSequenceOverLimit](Spend/PushLimitAgreement.lean)
  proves rejection by both clients on both targets at the first
  excess push, including a potential earlier constructor error.
* [KeyHashFixture.xReject_of_weight](Spend/KeyHashRejectX86.lean)
  binds a P2PKH mismatch on the selected input to the actual x86-64
  btcd error return. The independent script check also rejects.
* [Spend.scriptCheck_failedParse](Spend/KeyHashFailedParse.lean) proves
  rejection for a failed SEC1 or signature parse under clear flags.
  This includes zero and out-of-range scalars accepted by lax DER.
* [Spend.scriptCheck_keyHashCode](Spend/KeyHashCode.lean) proves which
  legacy script code the selected signature uses. An exact match of
  the entire signature with the key hash removes its 21-byte push.
  [The serialized field](Spend/KeyHashCodeBytes.lean) prefixes the
  remaining four bytes or the original 25 bytes with their length.
* [Spend.keyHashCode_tokens](Spend/KeyHashTokens.lean) follows each
  complete token to the end of either script code. The cursor crosses
  the whole hash push even when its payload contains `0xab`.
* [Spend.keyHashCursor_take](Spend/KeyHashDeletion.lean) checks the
  comparison at each token start, including both sides of the hash
  push. Only offset 2 can match. `keyHashDeletion_bytes` identifies the
  two retained fragments and `keyHashDeletion_length` accounts for
  the removed bytes using the exact match count.
* [KeyHashFixture.signatures_four_of_weight](Spend/KeyHashSignatures.lean)
  reaches both btcd signature parsers and both Core EvalChecksig calls
  on a matching key, and identifies the required legacy ECDSA verdict.
* [KeyHashFixture.single_digests_four_of_weight](Spend/KeyHashLegacySingleFour.lean)
  gives the same legacy digest on all four paths for matching P2PKH
  inputs with parseable operands and no output at the SINGLE index.
  [A signed third input](Spend/LegacyHashParsedSignature.lean) passes
  `scriptCheck` and reaches four returns with the digest one.
  Public success on all four targets remains open.
  [The signature fields](Spend/LegacyHashSignedPair.lean) both fit
  the compact parser. The four Core crypto contracts admit replies
  with verification code one for the same signed input.
  [A second example](Spend/LegacyHashInvalidPair.lean) uses
  the same key commitment and hash type. Both parsers succeed on
  the key and strict DER signature. The ECDSA equation fails and
  `invalidSingle_rejects` proves that `scriptCheck` rejects.
* [KeyHashFixture.agree_all_pair_four_of_weight](Spend/KeyHashAllPairAgreement.lean)
  proves that both btcd and both Core returns agree with Script on
  the same parsed SIGHASH_ALL spend. [Two examples](Spend/LegacyHashAllFour.lean)
  share a signing message and give opposite public verdicts.
* [KeyHashFixture.agree_all_strict_four_of_weight](Spend/KeyHashShortAllAgreement.lean)
  and [the missing-output SINGLE theorem](Spend/KeyHashShortSingleAgreement.lean)
  derive the measured fields from successful parsing of strict DER.
  [The examples](Spend/LegacyHashShortFour.lean) give opposite results
  for a 72-byte signature and a nine-byte signature on the same digest.
* [KeyHashFixture.agree_matched_go_of_weight](Spend/KeyHashMatchedGo.lean)
  covers both btcd targets for a matching P2PKH hash and two
  nonempty pushes with flags clear, for every final signature byte
  and either parser outcome.
* [SecpParse.laxFields_of_parse](Core/SecpLaxFields.lean) identifies
  both INTEGER payloads and the ignored bytes of any successful
  lax DER parse. [Faithful.composedLax](Core/SecpLaxReadback.lean)
  recovers the signature test from replies on the retained bytes.
  Either overflowing scalar clears both compact fields.
* [KeyHashFixture.agree_all_encoded_four_of_weight](Spend/KeyHashEncodedAllAgreement.lean)
  and [the missing-output SINGLE theorem](Spend/KeyHashEncodedSingleAgreement.lean)
  cover a matching parsed key and every strict DER encoding,
  including zero and overflowing scalars. [Six examples](Spend/LegacyHashEncodedFour.lean)
  distinguish the btcd parser result from the four public verdicts.
* [UnexpectedWitness.agree_of_weight](Spend/UnexpectedWitnessAgreement.lean)
  checks both btcd constructors with P2SH and WITNESS enabled and
  all other consensus bits free. Two bounded complete scripts, a
  nonempty locking script matching neither template and a positive
  witness count lead to error 63. [P2PKH](Spend/KeyHashUnexpected.lean)
  includes the strict and long ALL examples.
* [FlaggedConstructors.branches_of_weight](Spend/KeyHashMatch.lean)
  covers both btcd targets for a selected P2PKH input with two
  complete nonempty pushes. WITNESS requires P2SH. An unexpected
  witness gives NewEngine error 63. Otherwise a
  [key hash mismatch](Spend/KeyHashMismatchAgreement.lean)
  gives Execute error 21. Both errors agree with `scriptCheck`.
  A match reaches [both legacy parsers](Spend/KeyHashParser.lean)
  with the original flags, input index, transaction body and bytes.
* [RV64](RV64/EngineWitnessFlagSeparator.lean) and
  [x86-64](X86/EngineWitnessFlagSeparator.lean) retain the zero
  code separator from entry into the locking script through HASH160,
  the commitment comparison and dispatch to CHECKSIG. The signing
  script can therefore start at byte zero.
* [ParserReached.encoding](Spend/KeyHashEncodingRequest.lean)
  separates the hash type from the exact signature bytes passed to
  `checkSignatureEncoding`. [The Script rule](Spend/SignatureGate.lean)
  distinguishes a single hash-type byte from an empty signature.
* With DERSIG set, [EncodingReached.length](Spend/KeyHashEncodingLength.lean)
  follows both checkers to the same length branch. A single hash-type
  byte reaches the short-body path and fails Script's DER rule.
* [FlaggedConstructors.encoding_of_weight](Spend/KeyHashEncodingDecision.lean)
  connects both branches to the selected spend. With DERSIG off,
  both encoding checks return nil on each machine and the
  [public-key parser](Spend/KeyHashKeyParser.lean) receives the
  original key.
* [DerFailure.classify_none_iff_strict](Spend/DerFailure.lean)
  proves that a nonempty signature passes all fifteen encoding
  tests exactly when its bytes before the hash type are strict DER.
  With DERSIG set, `SignatureLength.branch` on
  [RV64](RV64/EngineWitnessDerBranch.lean) and
  [x86-64](X86/EngineWitnessDerBranch.lean) reaches the branch
  selected by that classifier. On success, `DerBranch.parseKey`
  follows the nil return into the public-key parser on
  [RV64](RV64/EngineWitnessDerKey.lean) and
  [x86-64](X86/EngineWitnessDerKey.lean).
* On failure, `DerReply.reject` returns the selected error interface
  to the parser on [RV64](RV64/EngineWitnessDerReturn.lean) and
  [x86-64](X86/EngineWitnessDerReturn.lean). CHECKSIG copies the
  verifier record twice before it tests the error. The
  [RV64](RV64/EngineWitnessDerClassify.lean) and
  [x86-64](X86/EngineWitnessDerClassify.lean) proofs of
  `DerClassify.bit` read the same script-error type from the source
  and target descriptors. The [assignment contract](Spend/DerAssignment.lean)
  copies the three words to the fresh target and preserves the source.
* On [RV64](RV64/EngineWitnessDerExecution.lean) and
  [x86-64](X86/EngineWitnessDerExecution.lean),
  `ReachedCheckSig.der_execute` follows that same error through
  the dispatcher to the caller of `Execute`. The nil test fails.
  The caller sees the original code, message pointer and length
  for every permitted choice of scratch memory.
* [LengthReached.rejectDer](Spend/KeyHashDerTerminal.lean) uses
  one signature to select the error on both targets. The runtime
  can choose the scratch bytes for conversion, allocation and
  assignment independently on each machine.
* [KeyParserReached.answers](Spend/KeyHashParseAnswers.lean)
  checks the key-success branch on both targets. Only a successful
  key parse requests a signature parse. The modeled services consume
  the selected key and signature prefix. Either parse failure forces
  `scriptCheck` to reject.
* [FlaggedConstructors.parser_of_weight](Spend/KeyHashParserDecision.lean)
  follows the DERSIG-off path through both checked returns from
  `parseBaseSigAndPubkey`. [EncodingDecision.parserAgreement](Spend/KeyHashParserResult.lean)
  identifies the common method word and nil-error test. A successful
  parse still leaves signature verification and the two matching
  Execute returns open under these flags.
* [ResultsReached.choose](Spend/KeyHashVerifierChoice.lean) follows
  the parser's error tag to the enclosing verifier's record branch.
  A nil error selects the [second script](Spend/VerifierScript.lean),
  all 25 bytes of the locking program, and the signature prefix.
  A non-nil error selects the path that will clear the record.
* [ChoicesReached.build](Spend/KeyHashVerifierRecord.lean) follows
  both verifier constructors back to CHECKSIG. A parse error
  clears the 288-byte result and implies Script rejection. On
  success CHECKSIG receives the base-verifier tag and fields.
* [RecordsReached.route](Spend/KeyHashVerifierRoute.lean) follows
  both copies of each verifier record. On success, both handlers
  enter `sigVerifier.Verify` with the saved receiver. On failure,
  the allocation and classification replies lead to a false result
  for every choice of scratch memory.
* [NullFailFlags](Spend/NullFailFlags.lean) proves the NULLFAIL
  bit is clear in every consensus flag word. Given a false result
  and that word in the engine, the [RV64](RV64/ExecuteSigDecision.lean)
  and [x86-64](X86/ExecuteSigDecision.lean) `sigFalseWith` proofs
  reach the empty result slice at the publication site.
* [RoutesReached.terminal](Spend/KeyHashVerifierTerminal.lean)
  carries each parse error through that test, the nil push and the
  public Execute return. [RV64](RV64/EngineWitnessFlagTerminal.lean)
  and [x86-64](X86/EngineWitnessFlagTerminal.lean) both return
  `ErrEvalFalse` (10) at depth zero.
* [FlaggedConstructors.verifier_of_weight](Spend/KeyHashVerifierDecision.lean)
  ties both returns to `scriptCheck` for the selected two-push P2PKH
  spend. This covers a matching hash with DERSIG off and either a
  failed key parse or a failed signature parse. Two successful parses
  reach the verifier.
* [TerminalsReached.remove](Spend/KeyHashVerifierRemoval.lean)
  follows the successful parses through the base verifier to
  `removeSignature`. Both [RV64](RV64/EngineWitnessFlagRemoval.lean)
  and [x86-64](X86/EngineWitnessFlagRemoval.lean) supply the locking
  script and the full signature, including the hash type. Applying
  `findAndDelete` to those operands gives the independent signing
  script.
* `RemovalReached.scan` continues from that call on
  [RV64](RV64/EngineWitnessFlagScriptCode.lean) and
  [x86-64](X86/EngineWitnessFlagScriptCode.lean). Both helpers
  build the push encoding, scan the locking program and return
  `keyHashCode` for every pair of allocator scratch choices.
  `RemovalReached.restored` preserves the original engine fields.
* [FlaggedConstructors.signing_of_weight](Spend/KeyHashSigningDecision.lean)
  retains the earlier rejections and follows two successful parses
  to both `calcSignatureHash` entries. [RemovalsReached.sign](Spend/KeyHashSigningCall.lean)
  uses the selected transaction, input index, final signature byte
  and returned signing script on [RV64](RV64/EngineWitnessFlagHashCall.lean)
  and [x86-64](X86/EngineWitnessFlagHashCall.lean).
* [FlaggedConstructors.signing_modes_of_weight](Spend/KeyHashSigningModes.lean)
  reads the method byte on each machine. Only SINGLE reads the output count.
  If SINGLE has no output at the selected input index, the
  [RV64](RV64/EngineWitnessFlagSingle.lean) and
  [x86-64](X86/EngineWitnessFlagSingle.lean) callees return the
  exceptional digest `Sighash.one`. Every other mode reaches the
  script filter with the same flags and transaction.
* `ReachedCheckSig.noCache` reads the nil signature cache from
  the original [RV64](RV64/EngineWitnessFlagCache.lean) and
  [x86-64](X86/EngineWitnessFlagCache.lean) engines. Given the
  exceptional digest return, `RemovalReached.dispatch` follows
  the selectors to `ECDSAVerify` on
  [RV64](RV64/EngineWitnessFlagSigningDispatch.lean) and
  [x86-64](X86/EngineWitnessFlagSigningDispatch.lean). Both
  paths retain the flags, input index and transaction body.
* `RemovalReached.request` identifies the three arguments of those
  [RV64](RV64/EngineWitnessFlagSigningRequest.lean) and
  [x86-64](X86/EngineWitnessFlagSigningRequest.lean) calls. Reading
  the key, signature prefix and exceptional digest from each
  machine gives the `keyHashSignature` verdict under the existing
  ECDSA contract.
* Given a scoped reply, [ProofGrant.returnsWith](RV64/EngineWitnessProofReturn.lean)
  follows all four RV64 returns to CHECKSIG.
  [ProofReturned.handlerFor](RV64/EngineWitnessProofHandler.lean)
  retains the measured Boolean and
  [original flags](RV64/EngineWitnessProofKept.lean).
  Given the checked x86-64 return and parser state,
  [CryptoReturned.handlerWith](X86/EngineWitnessDispatchHandler.lean)
  recovers the engine, flag word and caller slots.
* [FlaggedConstructors.signing_execute_of_weight](Spend/KeyHashSigningExecute.lean)
  follows the selected two-push input through the witness and hash
  checks. With a matching hash and DERSIG clear, a failed parse
  returns false. When SINGLE has no matching output, a successful
  parse reaches the existing ECDSA contract. The
  [RV64](RV64/EngineWitnessFlagSigningHandler.lean) and
  [x86-64](X86/EngineWitnessFlagSigningHandler.lean) handlers
  receive its Boolean. Both [RV64](RV64/EngineWitnessFlagSigningExecute.lean)
  and [x86-64](X86/EngineWitnessFlagSigningExecute.lean) then return
  from Execute at depth zero. The caller's nil test agrees with
  `scriptCheck` on either result.
* [EncodingReached.admitted](Spend/KeyHashAdmittedKey.lean)
  reaches the key parser with DERSIG clear or with DERSIG set and
  a strict signature body. `AdmittedKey.agreement` checks the same
  key, signature, hash type, flags and transaction on both machines.
* [FlaggedConstructors.signing_admitted_of_weight](Spend/KeyHashAdmittedSigning.lean)
  follows both btcd binaries for a matching P2PKH spend under either
  encoding rule. An unexpected witness still stops at `NewEngine`.
  Otherwise [parse failures](Spend/KeyHashAdmittedTerminal.lean)
  return false. With a successful parse and no corresponding SINGLE
  output, [both callers](Spend/KeyHashAdmittedExecute.lean) receive
  the Script verdict under the ECDSA contract. The other successful
  paths reach the script filter.
* [FlaggedConstructors.admitted_execute_of_weight](Spend/KeyHashAdmittedReturned.lean)
  follows the remaining signing modes to the public btcd return on
  both architectures. For a matching key and an admissible signature
  encoding, the original caller receives the flagged Script verdict.
  The [RV64](RV64/EngineWitnessFlagOrdinary.lean) and
  [x86-64](X86/EngineWitnessFlagOrdinary.lean) proofs retain the
  selected transaction, hash type and flags through serialization,
  the digest and the reply to the signature check.
* [Flagged.existsZeroReturn_of_weight](RV64/VerifyZeroOutcome.lean)
  proves Core on RV64 rejects all four empty pushes followed by a
  nonempty key. Its reader advances by the first token's byte size.
  The saved caller sees zero in `x10` and status 2 on a hash match
  or 11 on a mismatch.
* [Backup.existsZeroReturn_of_weight](X86/VerifyZeroPublic.lean)
  proves Core on x86-64 rejects every such pair. The caller sees zero
  in `RAX` and the exact script error through the saved pointer.
  `NullAtHash.verifyReturn` covers every permitted hash and comparison
  response at the reached calls.
* [Candidate.agree_four_of_weight](Spend/CandidateFour.lean)
  proves all four binaries reject a selected input when scriptSig
  ends in an incomplete token after zero to 1,000 data pushes of
  one to 520 bytes each. Each script fits in 10,000 bytes. Every
  locking script qualifies, including active P2SH. `core_of_limits`
  handles both a failed first read and a failed read with a populated
  stack. `FourObserved.readbacks` recovers all four return addresses,
  both Core status words (15) and both btcd error codes (48 for
  active P2SH, 27 otherwise) from those same terminal states.
* [Malformed.agree_suffix_four_of_weight](Spend/FullSuffixFour.lean)
  proves that both btcd and Bitcoin Core reject the selected input
  on RV64 and x86-64 when a read fails after one to 1,000 pushes
  of one to 520 bytes each. Each script fits in 10,000 bytes and
  the locking script has any length except 23. The P2PKH corollary
  discharges both locking script bounds for a 20-byte commitment.
  `SuffixObserved.readbacks` recovers the original return addresses,
  error 27 from both btcd objects and status 15 from both Core slots.
* [Full.suffix](X86/VerifySuffixPublic.lean) proves that
  Core on x86-64 returns zero with error 15 after a failed read. The [interpreter](X86/EvalSuffixPrefix.lean)
  reads the complete prefix before the failure. The
  [verifier](X86/VerifySuffixRoute.lean) releases every payload and
  then the full slot array before it returns.
* [Full.suffix](RV64/VerifyFullSuffix.lean) proves that Core on
  RV64 returns zero with error 15 after one to 1,000 complete
  pushes and a failed read. Each push supplies 1–520 bytes.
  [EvalScript](RV64/EvalSuffix.lean) preserves those payloads
  in order, and the [verifier](RV64/VerifySuffixCleanup.lean)
  releases them before it returns.
* [Parses.failedSuffix](Spend/FailedSuffix.lean) proves that a
  truncated next push preserves the tokens already read from a
  complete script. The longer script fails both `Parses` and
  `isPushOnly`. For a malformed script, `readAll_nil_iff_firstFailure`
  identifies exactly when the first read failed.
* [Malformed.agree_four_of_weight](Spend/FullTruncatedFour.lean)
  proves four rejections when the first scriptSig read fails,
  both scripts fit in 10,000 bytes each, and the locking script
  length differs from 23. `agree_keyHash_four_of_weight` applies
  this result to every P2PKH locking script. `FourObserved.readbacks`
  reads error 27 from both btcd callers and 15 from both Core callers.
* [FullUnlock.loaded](Core/FullUnlockEntry.lean) preserves the
  original checker and locking script as it loads a scriptSig of up
  to 10,000 bytes. The Core verifiers on
  [RV64](RV64/VerifyFullTruncated.lean) and
  [x86-64](X86/VerifyFullTruncated.lean) return error 15 if the
  first token read fails. The locking script may also occupy all
  10,000 bytes.
* [FlaggedConstructors.agree_truncated_four_of_weight](Spend/KeyHashTruncatedFour.lean)
  proves both clients reject a P2PKH input if the first scriptSig
  token is truncated and scriptSig fits in 3,840 bytes. The caller
  reads error 27 from [both btcd constructors](Spend/MalformedConstructors.lean)
  and error 15 from both Core verifiers.
* [Candidate.both_malformed_of_weight](Spend/CandidateConstructors.lean)
  covers any malformed scriptSig and any scriptPubKey up to 10,000
  bytes each. Both btcd constructors return a nil engine.
  `Constructors.readbacks` reads error 48 when P2SH is enabled and
  the lock matches, and error 27 otherwise. On the active path,
  `both_notPushOnly_of_weight` also covers a scriptSig that parses
  completely but fails the push-only check.
* [WitnessCaller.reloadWitness](Spend/CandidateMemory.lean) proves
  that storing the selected witness length again leaves every byte
  unchanged. `reloadRV64` and `reloadX86` show that the ordinary
  parser can start from the same caller image as the scanner.
  `Candidate.reject` on [RV64](RV64/EngineCandidateReturn.lean) and
  [x86-64](X86/EngineCandidateReturn.lean) checks the active path
  from the installed caller through the scanner and final conversion.
* `Malformed.rejectOutside_of_weight` on
  [RV64](RV64/EngineCandidateOutside.lean) and
  [x86-64](X86/EngineCandidateOutside.lean) proves btcd rejects a
  malformed scriptSig if P2SH is disabled or the locking script
  fails the template test. Both scripts fit in 10,000 bytes each.
  For a 23-byte lock, `rejectOutside` uses the [P2SH bit](Spend/CandidateFlags.lean)
  and the actual locking bytes. `Path.readback` recovers a nil engine
  and error 27 from the returned interface.
* [parses_of_scriptHash](Spend/CandidateParse.lean) proves a matching
  lock parses for any 20-byte hash. `notPushOnly_of_malformed` rules
  out a push-only scriptSig when any token read fails.
  `Candidate.pushInput` supplies the scanner with the selected bytes
  on [RV64](RV64/EngineCandidateAccess.lean) and
  [x86-64](X86/EngineCandidateAccess.lean). `Candidate.responses` on
  [RV64](RV64/EngineCandidateRuntime.lean) and
  [x86-64](X86/EngineCandidateRuntime.lean) handles the tokenizer's
  two helper calls and the constructor's final conversion.
  [copyBox](Spend/CandidateStorage.lean) copies all three error words
  outside the caller frame and preserves live memory.
* `Malformed.reject_of_weight` on
  [RV64](RV64/EngineMalformedPath.lean) and
  [x86-64](X86/EngineMalformedPath.lean) proves btcd rejects a
  scriptSig with a malformed token at any offset. Both scripts fit
  in 10,000 bytes each and the locking script has length other than
  23. `Path.readback` identifies the nil engine and the returned
  error interface pointing to code 27.
* [Backup.truncatedReturn_of_weight](X86/VerifyTruncatedPublic.lean)
  proves Core on x86-64 returns error 15 if the first scriptSig
  token is truncated. The caller supplies up to 3,840 bytes. The
  [verifier path](X86/VerifyTruncated.lean) retains the checked RET,
  frame and status word.
* [Flagged.existsTruncatedReturn_of_weight](RV64/VerifyTruncatedOutcome.lean)
  proves Core on RV64 rejects a scriptSig whose first token is
  truncated. For a scriptSig of up to 3,840 bytes the verifier
  replaces the status with 15, restores the caller and returns zero
  in `x10`. The selected input also fails `scriptCheck`.
* [ZeroKeyPush](Spend/ZeroKeyPush.lean) describes a signature push
  of zero to 520 bytes followed by an empty public key push.
  [ZeroKeyPush.pair_iff](Spend/ZeroKeyPair.lean) characterizes the
  two original tokens and requires them to consume all of scriptSig.
  `ZeroKeyPush.eval` places the empty key above the signature.
  [scriptCheck_keyHashZeroKey](Spend/KeyHashZeroKey.lean) proves the
  independent P2PKH verdict is false for every consensus flag word,
  witness and 20-byte commitment. `verifyScript_keyHashZeroKey` gives
  the exact error after the hash comparison and encoding check.
* [ZeroKeyPush.dispatch](Spend/ZeroKeyDispatch.lean) reads the
  original signature and empty key. Each opcode selects OP_0 or
  a positive data opcode. On [RV64](RV64/ExecuteZeroKeySwitch.lean)
  and [x86-64](X86/ExecuteZeroKeySwitch.lean),
  `executeZeroKeySwitchHolding` follows the successful btcd
  constructor return through both pushes and DropN. With the
  supplied runtime and CLEANSTACK off, execution reaches byte zero of
  the locking script with both slots intact and no pending error.
* [RV64](RV64/EngineWitnessZeroKeyDup.lean) and
  [x86-64](X86/EngineWitnessZeroKeyDup.lean) prove
  `Constructed.duplicateZeroKey` from the returned btcd engine and
  the installed verifier layout. OP_DUP copies the empty key into
  slot two. The signature and original key remain in slots zero and
  one when Step reaches HASH160 at byte one of the locking script.
* [ReachedSha.finishHashZeroKey](X86/EngineWitnessZeroKeyHashBack.lean)
  follows btcd on x86-64 through HASH160 with an empty second push.
  [ReachedSha.emptyArguments](X86/EngineWitnessZeroKeyShaService.lean)
  recovers the actual slice and its zero length. For all three
  scratch memories, Step resumes at +331 with the signature, key and
  20-byte digest in the three stack slots.
* [ReachedZeroKeySha.finishHashZeroKey](RV64/EngineWitnessZeroKeyHashBack.lean)
  follows the RV64 btcd hash handler through the three service
  replies and linked returns. The
  [empty request](RV64/EngineWitnessZeroKeyShaReply.lean) uses the
  existing memory effect. Step resumes at +214 with HASH160 of the
  empty vector above the signature and original empty key.
* [ReturnedZeroKeyHash.compareZeroKey](X86/EngineWitnessZeroKeyEqual.lean)
  tests the empty key's digest against the installed commitment on
  x86-64. [ComparedHash.rejectZeroKey](X86/EngineWitnessZeroKeyBranches.lean)
  returns error 21 on mismatch. On equality,
  `ComparedHash.checkSigZeroKey` reaches CHECKSIG with the original
  signature and empty key.
* [ReachedCheckSig.zeroExecuteZeroKey](X86/EngineWitnessZeroKeyTerminal.lean)
  returns `ErrEvalFalse` on x86-64 when the commitment matches and
  both pushes are empty.
  [ReachedCheckSig.invokeZeroKey](X86/EngineWitnessZeroKeyVerifier.lean)
  enters the legacy verifier for a nonempty signature with the
  original bytes, empty key descriptor and live constructor fields.
* [VerifierCall.parseZeroKey](X86/EngineWitnessZeroKeyParser.lean)
  follows both x86-64 verifier calls to the byte parser.
  [EmptyKeyParserCall.encoding](X86/EngineWitnessZeroKeyEncoding.lean)
  saves the three empty-key words and splits off the method byte.
  [EmptyKeyEncodingRequest.length](X86/EngineWitnessZeroKeyLength.lean)
  selects the DERSIG length branch on the remaining signature bytes.
* [EmptyKeyEncodingRequest.keyCall](X86/EngineWitnessZeroKeyParseDer.lean)
  reaches the x86-64 public-key parser when DERSIG is clear or the
  signature passes the DER check. The
  [checked request](X86/EngineWitnessZeroKeyParseCall.lean) preserves
  the signature and the readable zero-length key descriptor.
  `KeyParserCall.emptyKeyArguments` proves the old reply declines it.
* [zeroKeyParseReply_iff](X86/EngineWitnessZeroKeyParseReply.lean)
  characterizes the x86-64 reply at the public-key parser by its
  entry, return word and zero key length. `zeroKeyParseReply_disjoint`
  excludes the previous service.
  [KeyParserCall.answerZeroKey](X86/EngineWitnessZeroKeyParseExit.lean)
  returns a zero byte and reaches the key error branch at +398.
* [Constructed.compareZeroKey](RV64/EngineWitnessZeroKeyCompare.lean)
  starts at the returned btcd engine and compares the hash of the
  empty key against the locking commitment. The
  [commitment push](RV64/EngineWitnessZeroKeyNext.lean) uses the
  [same Step cursor](RV64/EngineWitnessFlagNext.lean) for empty and
  nonempty keys. Both original items remain after the comparison.
* [ParserCall.returnFrame](X86/EngineWitnessParserReturnFrame.lean)
  and [EncodingRequest.returnFrame](X86/EngineWitnessEncodingReturnFrame.lean)
  project the saved x86-64 parser and encoding fields.
  [EmptyKeyParserCall.returnFrame](X86/EngineWitnessZeroKeyFrame.lean)
  and `EmptyKeyEncodingRequest.returnFrame` supply the same fields
  for an empty key. The signature prefix fits the original slice.
* [KeyParserCall.executeZeroKey](X86/EngineWitnessZeroKeyParserReturn.lean)
  returns btcd error 10 for a failed empty-key parse.
  The [parser result](X86/EngineWitnessZeroKeyParserResult.lean)
  and [handler route](X86/EngineWitnessZeroKeyParserRoute.lean) use
  the same engine, stored method byte and saved caller frames.
  `EmptyKeyParserReturn.observed` reads the rejected interface.
* [ReachedCheckSig.invokeSignature](RV64/EngineWitnessFlagVerifier.lean)
  passes a nonempty bounded signature to the legacy verifier.
  [VerifierCall.parseZeroKey](RV64/EngineWitnessZeroKeyParser.lean)
  keeps the empty slice and the constructor fields.
  [KeyParserCall.answerZeroKey](RV64/EngineWitnessZeroKeyParseExit.lean)
  uses the checked zero-length service and the measured branch to reach
  the key failure block.
* [The x86-64 encoding failure](X86/EngineWitnessDerErrorEntry.lean)
  accepts the measured encoding return frame. The original parser
  caller projects this frame and still returns the same classified
  [error record](X86/EngineWitnessDerPropagation.lean).
* [KeyParserCall.executeZeroKey](RV64/EngineWitnessZeroKeyParserReturn.lean)
  returns btcd error 10 to the original RV64 Execute caller after a
  rejected empty key. `EmptyKeyParserReturn.observed` recovers the
  caller's rejected verdict for every scratch choice.
* [ReachedCheckSig.derZeroKey](X86/EngineWitnessZeroKeyDerReturn.lean)
  returns the classified signature encoding error on x86-64 before
  the empty-key parser can run.
* [zeroKey_construct_of_weight](Spend/KeyHashZeroKeyConstructors.lean)
  proves Script rejects the selected empty-key input and supplies
  both btcd constructors. Unexpected witness data selects the
  constructor error. Otherwise both returned states carry the
  selected input index and the active witness count.
* [SignatureEncodingFrame.length](RV64/EngineWitnessFlagLength.lean)
  reads the original RV64 signature length. With DERSIG set,
  [ReachedCheckSig.derZeroKey](RV64/EngineWitnessZeroKeyParseDer.lean)
  returns the classified signature fault. Otherwise a permitted
  signature reaches the empty-key parser via `SignatureEncodingFrame.keyCall`.
* [zeroKeyFault_eq_some](Spend/ZeroKeyFault.lean) selects a DER error
  exactly for a nonempty malformed signature when DERSIG is set.
  [Returned.executeZeroKeyX86](Spend/KeyHashZeroKeyX86.lean) returns
  the x86-64 Execute state for every hash comparison, signature
  and service scratch choice. `ZeroKeyObserved` reads the exact error.
* [Returned.executeZeroKeyRV64](Spend/KeyHashZeroKeyRV64.lean) returns
  a rejected RV64 Execute state for every comparison and signature.
  The selected input and original flags determine whether the error
  is EQUALVERIFY, a signature encoding error or a false final stack.
* [go_zeroKey_of_weight](Spend/KeyHashZeroKeyAgreement.lean)
  rejects an empty public key on both btcd targets with the Script
  verdict for the selected input. The constructor states precede
  all 16 independent scratch choices.
  [agree_go_zeroKey_of_weight](Spend/KeyHashZeroKeyObserved.lean)
  gives both states at `0x5000`. [GoZeroKeyObserved.errors](Spend/KeyHashZeroKeyErrors.lean)
  identifies the first error and `GoZeroKeyObserved.sameError` equates
  the loaded error numbers and description lengths.
* [boundedKeyHash_of_reads](Spend/KeyHashBoundedReads.lean)
  classifies two complete data pushes of at most 520 bytes each.
  `BoundedKeyHashReads.pair_iff` and `KeyHashPushes.not_zeroKeyPush`
  distinguish the existing push cases from an empty public key.
  `BoundedKeyHashReads.length` bounds the input script at 1,050 bytes.
* [agree_go_boundedKeyHash_of_reads](Spend/KeyHashGoBounded.lean)
  proves both btcd callers return the Script verdict for two complete
  bounded data pushes and a twenty-byte P2PKH commitment.
  `GoBoundedKeyHashObserved.readbacks` identifies both return PCs
  and the active nil tests.
* [zeroKeyTrace_of_weight](RV64/VerifyZeroKeyTraceAll.lean)
  joins the loaded Core RV64 VerifyScript caller to its actual return
  for a mismatched empty-key hash. A single guarded runtime service
  covers the allocator and both hash methods. The caller sees a
  restored register frame, a false result and script error 11.
* [zeroKeySigCall_of_weight](RV64/VerifyZeroKeySigSelected.lean)
  reaches Core RV64's linked EvalChecksig helper when the commitment
  equals HASH160 of the empty key.
  [zeroKeySigTrace_of_weight](RV64/VerifyZeroKeySigTrace.lean)
  retains the caller, checker, witness and selected transaction.
* [ZeroKeySigCall.bothResult](RV64/VerifyBothNullResult.lean)
  takes two empty operands through the linked RV64 checker. The helper
  clears the result byte and restores the interpreter frame.
  [VectorFramedResult.selectBothNull](RV64/VerifyBothNullConsume.lean)
  consumes the two null headers without a delete.
* [ZeroKeyResultDepth.exit](RV64/VerifyZeroKeyResultExit.lean)
  returns from EvalScript with one false item and a cleared status word.
  [ZeroKeyResultExit.finishFalse](RV64/VerifyZeroKeyResultReturned.lean)
  tests that item, releases the optional saved copy and active array,
  restores the caller and returns zero with error 2. These lemmas start
  from the indicated intermediate states.
* [StackCopy.returns_nullGrowth](RV64/StackCopyEmptyGrowth.lean)
  checks the RV64 helper that grows a full vector for an empty push.
  It moves the old headers, appends a null header and releases the old
  allocation. [returns_withZeroKey](RV64/EvalBothZeroPushed.lean)
  uses this path whether the first push is empty or has a payload.
* [unlockZeroKey](RV64/VerifyZeroKeyUnlock.lean) follows Core's RV64
  verifier from entry through the first EvalScript return. The two
  stack entries agree with `ZeroKeyPush.eval`. With the P2SH bit set,
  [backupZeroKeyPair](RV64/VerifyZeroKeyPair.lean) copies both entries.
  Only a nonempty signature needs a separate payload allocation.
* [lockZeroKey](RV64/VerifyZeroKeyLock.lean) reaches the second
  interpreter call with the same items, flag word and selected witness.
  [ZeroKeyLockCall.enterDup](RV64/VerifyZeroKeyContext.lean) reaches
  the first OP_DUP with the remaining locking bytes intact. This
  checks entry to the opcode. The final VerifyScript return is outside
  this result.
* [Prefix.emptyStep](RV64/EvalDupZeroKeyStep.lean) follows OP_DUP
  when the top item is an empty key. The full two-slot array grows to
  four slots and the third slot holds another empty key.
  [ZeroKeyLockCall.duplicate](RV64/VerifyZeroKeyDup.lean) supplies
  the original arguments and preserves the signature.
* [ZeroKeyDuplicated.enterHash](RV64/VerifyZeroKeyEnter.lean) takes
  that stack to the linked HASH160 handler. The cursor has advanced
  two bytes. The commitment push, EQUALVERIFY and CHECKSIG remain
  unread. `ZeroKeyHashEntry.backup` recovers the P2SH selector and
  corresponding saved stack from the reached state.
* [ZeroKeyHashEntry.digest](RV64/VerifyZeroKeyHashThrough.lean)
  follows RV64 Core from the HASH160 handler to the final method
  return. SHA-256 receives the empty vector. RIPEMD-160 receives
  the resulting digest. [EmptyRipemdFinalizing.hashed](RV64/VerifyZeroKeyHashFrame.lean)
  reads the 20-byte HASH160 of the empty key at EvalScript +13070.
  For arbitrary scratch bytes at all four method calls, the reached
  state retains the three items, checker, flags and saved stack.
* [ZeroKeyHashEntry.index](RV64/VerifyZeroKeyIndex.lean) shows
  that the empty key leaves the RV64 allocation index at two after
  HASH160. [popNull and clearNullCall](RV64/VerifyZeroKeyPop.lean)
  drop the duplicate and reach the 20-byte request at the call
  with return address EvalScript +1912.
* [zeroKeyReply_digest](RV64/VerifyZeroKeyPool.lean) proves the
  allocator fixture returns payload two and advances to index three
  at this site. [ZeroKeyUnlocked.replay](RV64/VerifyZeroKeyReplayUnlock.lean),
  [ZeroKeyLockCall.replay and ZeroKeyHashEntry.replay](RV64/VerifyZeroKeyReplayLock.lean)
  and [EmptyWriting.replay](RV64/VerifyZeroKeyReplayHash.lean)
  recover the same earlier states under this service, including the
  optional P2SH backup and both empty and nonempty signatures.
* [VectorHashed.allocateEmpty](RV64/VerifyZeroKeyAllocate.lean)
  reaches the RV64 Core allocator with the actual empty-key digest.
  [EmptyCopied.vectorStacked](RV64/VerifyZeroKeyStacked.lean)
  follows the copy and release to EvalScript +460. The signature,
  null key and digest occupy three entries in the four-slot array.
  [EmptyStacked.index](RV64/VerifyZeroKeySupply.lean) proves the
  allocation index is now three.
* [ZeroKeyHashEntry.decision](RV64/VerifyZeroKeyDecisionThrough.lean)
  carries the RV64 Core interpreter through the commitment push,
  comparison and Boolean branch for every admitted comparison reply.
  If the hashes differ,
  [ZeroKeyHashEntry.mismatch](RV64/VerifyZeroKeyMismatch.lean)
  returns zero and error 11 to VerifyScript +328. The saved stack
  and caller registers survive the return.
* [zeroKeyRejectCommitment_of_weight](RV64/VerifyZeroKeyRejectWeight.lean)
  proves the RV64 Core return agrees with `scriptCheck` for a
  selected empty-key P2PKH spend whose commitment differs from
  HASH160 of the empty vector. It uses the block weight bound,
  selected input, ordered spent coins and original flag word.
  [ZeroKeyRejectsCommitment.witness](RV64/VerifyZeroKeyRejectWitness.lean)
  reads the final zero in `x10` and error 11 at the caller's return
  address `0x6200`, with the saved registers restored.
* [FlaggedConstructors.agree_pushedKeyHash_four_of_reads](Spend/KeyHashPushedFour.lean)
  covers exactly two complete data pushes with a signature of 0 to
  520 bytes and a key of 1 to 520 bytes. The theorem gives all four
  caller PCs and verdicts. `FourPushedKeyHashObserved.status` gives
  the exact Core status on each ISA.
* [KeyHashPushes.pair_iff](Spend/KeyHashPushPair.lean) characterizes
  the domain using the independent reader. `KeyHashPushes.zero`
  identifies all four empty encodings. For each one,
  [FourZeroSignatureObserved.errors](Spend/KeyHashZeroFour.lean)
  identifies both btcd errors.
* [FlaggedConstructors.agree_go_zeroSignature_of_weight](Spend/KeyHashZeroObserved.lean)
  proves the two btcd callers report the same false verdict for
  all four empty signatures. An unexpected witness reports error
  63 during construction. Otherwise a matching hash leads to
  error 10 and a mismatch to error 21. Each measured key check,
  on [RV64](RV64/EngineWitnessZeroCall.lean) and
  [x86-64](X86/EngineWitnessZeroCall.lean), uses the original offset.
* [KeyHashPushes.first](Spend/KeyHashPushes.lean) supplies the actual
  opcode, suffix and payload bound. Both
  [RV64](RV64/ExecuteKeySwitchPair.lean) and
  [x86-64](X86/ExecuteKeySwitchPair.lean) keep the signature in slot
  zero and the key in slots one and two. The key token starts at
  `signature.byteSize`. A hash match reaches
  [both CHECKSIG calls](Spend/KeyHashPushCheckSig.lean) and a
  [mismatch](Spend/KeyHashPushReject.lean) returns the error.
* [ZeroSignaturePush.encodings](Spend/ZeroSignatureEncoding.lean)
  identifies all four encodings of an empty signature push.
  [ZeroSignaturePush.readAll](Spend/ZeroSignaturePush.lean) keeps
  its opcode and the exact key token. The key payload has 1 to 520
  bytes and the complete scriptSig fits in 530 bytes.
* [scriptCheck_keyHashZeroSignature](Spend/KeyHashZeroSignature.lean)
  proves P2PKH rejects each encoding followed by a single such key
  push for every flag word. A hash mismatch fails EQUALVERIFY.
  A match leaves a false result on the stack.
* [FlaggedConstructors.agree_initialKeyHash_four_of_weight](Spend/KeyHashInitialFour.lean)
  covers two nonempty pushes or OP_0 followed by a nonempty key
  push. Both btcd and Bitcoin Core on RV64 and x86-64 return the
  same `scriptCheck` verdict for the selected input.
  `FourInitialKeyHashObserved.readbacks` identifies all four
  caller PCs and results. `FourInitialKeyHashObserved.status`
  gives the exact Core status word on both architectures.
* [FlaggedConstructors.agree_emptySignature_four_of_weight](Spend/KeyHashEmptyFour.lean)
  proves all four callers reject OP_0 and one nonempty key push.
  [Both Core returns](Spend/KeyHashCoreEmptyObserved.lean) report
  error 2 for a matching key or 11 for a mismatch.
  `FourEmptySignatureObserved.errors` identifies the btcd errors
  and the earlier constructor error for an unexpected witness.
* [FlaggedConstructors.agree_keyHash_four_of_weight](Spend/KeyHashFlaggedFour.lean)
  gives four public returns for the same selected P2PKH spend.
  Both btcd and Bitcoin Core on RV64 and x86-64 agree with
  `scriptCheck` for two nonempty pushes. `FourKeyHashObserved.readbacks`
  identifies the caller PCs and result registers on each branch.
  [Both Core status words](Spend/KeyHashCoreObserved.lean) agree on
  the first failed check.
  [CoreKeyHashObserved.abi](Spend/KeyHashCoreStatus.lean) proves
  that a zero status is equivalent to acceptance.
* [existsNullReturn_of_weight](RV64/VerifyNullOutcome.lean) proves
  that RV64 Bitcoin Core rejects the selected P2PKH spend when the
  unlocking script is `OP_0` followed by a nonempty key push.
  [The matching branch](RV64/VerifyNullCheckWeight.lean) agrees with
  `scriptCheck` and reports error 2. [The mismatched branch](RV64/VerifyNullRejectWeight.lean)
  agrees and reports error 11.
* [nullDecision_of_weight](RV64/VerifyNullSelectedDecision.lean)
  ties both RV64 comparison outcomes to the transaction and selected
  input. With a matching key, [nullCheckSig_of_weight](RV64/VerifyNullSelectedCheckSig.lean)
  reaches CHECKSIG with the same flags, saved stack, transaction
  body and witness projection.
* [NullMismatch.finish](RV64/VerifyNullRejected.lean) and
  [NullResultExit.finishFalse](RV64/VerifyNullResultReturned.lean)
  reach the original RV64 caller with a zero verdict. The status
  word is 11 for a hash mismatch and 2 for a false CHECKSIG result.
  [NullHashEntry.checkSig](RV64/VerifyNullCheckSig.lean) follows
  the matching branch for every permitted comparison reply.
* [VectorFramedResult.nullDepth](RV64/VerifyKeyHashNullDepth.lean)
  releases the key after CHECKSIG and publishes false in the first
  slot. [The empty signature](RV64/VerifyKeyHashNullSkip.lean) has
  no payload to release. The depth check returns to the RV64 loop.
* [NullReturnState.unwind](RV64/VerifyNullUnwind.lean) restores the
  RV64 verifier after the locking interpreter reports failure.
  [finishNullMismatch and finishNullFalse](RV64/VerifyNullMainReturn.lean)
  release the remaining stack allocations and return false.
* [NullHashEntry.decision](RV64/VerifyNullDecisionThrough.lean)
  follows the RV64 digest comparison for every permitted hash scratch
  value and comparison reply. [A mismatch](RV64/VerifyNullMismatch.lean)
  restores the locking caller with error 11. On the equality branch,
  [VectorAtSigCall.bind](RV64/VerifyVectorBound.lean) identifies the
  flags, base version and checker at the CHECKSIG call.
* [lockEmpty](RV64/VerifyNullLock.lean) reaches the locking call
  in RV64 Bitcoin Core after `OP_0` and one nonempty key push.
  [NullLockCall.duplicate](RV64/VerifyNullDup.lean) preserves the
  empty first slot. [NullHashEntry.stackHash](RV64/VerifyNullComplete.lean)
  places the computed digest above the original key for every choice
  of the four hash scratch memories. [NullHashEntry.push](RV64/VerifyNullCommitment.lean)
  puts the original 20-byte commitment in the fourth slot.
* [NullSigCall.finish](RV64/VerifyKeyHashNullReturned.lean) follows
  RV64 Bitcoin Core from CHECKSIG entry to the helper return for an
  empty signature. [The checker](RV64/VerifyKeyHashNullReject.lean)
  returns false for both key shapes. [NullSigResult.published](RV64/VerifyKeyHashNullResult.lean)
  shows that the helper reports opcode success and stores false
  in the caller's decision byte.
* [AfterZero.readKey](RV64/EvalInitialRead.lean) reads the key
  after `OP_0` in RV64 Bitcoin Core. [Loop.grow](RV64/EvalInitialGrow.lean)
  appends it while preserving the empty slot. On a successful
  return, [Loop.returned](RV64/EvalInitialPublished.lean) recovers
  both the stack and the protected caller inputs.
* [zeroKeyReturn_of_weight](X86/VerifyZeroKeyPublic.lean) proves
  rejection on x86-64 Core for a signature push followed by an empty
  key. The signature may be empty. Every permitted service reply ends
  at the original caller with its saved registers and RAX zero.
  [Three theorems](X86/VerifyZeroKeyStatus.lean) give the status word:
  11 for a hash mismatch, 23 for a malformed signature under DERSIG
  and 2 for a permitted one.
* [verifyZeroKeyReturn](X86/VerifyZeroKeyOutcome.lean) joins the
  branches from the installed x86-64 `VerifyScript` entry.
  [The mismatch](X86/VerifyZeroKeyReturn.lean) releases both stacks
  after EQUALVERIFY. [The encoding error](X86/VerifyZeroKeyDerReturn.lean)
  leaves both operands on the stack for the destructor.
* [ItemAtMethod.missing](X86/VerifyItemMethodKey.lean) takes the
  linked x86-64 `CheckECDSASignature` to its false block when the key
  vector has equal bounds. The `VerifyItem` modules repeat the push
  builder, `FindAndDelete` and the encoding checks for operands that
  may be null.
* [ZeroKeyPost.consume](X86/VerifyZeroKeyPopped.lean) discards both
  operands after a false x86-64 CHECKSIG. The null key skips its
  delete call. A nonempty signature is released once.
* [emptyGrowth](X86/VerifyZeroKeyDupService.lean) fixes the
  allocator replies for the empty OP_DUP copy on x86-64. `reserveCopy`
  also reserves the payload index that the copy leaves unused, so the
  digest keeps the pool address it has for a nonempty key.
* [NullFalseResult.finish](X86/VerifyNullFalseReturn.lean) proves that
  the x86-64 verifier reads the empty result as false, releases the
  active array and any backup, restores the saved registers and
  returns zero with status 2.
* [NullPost.exit](X86/VerifyNullPostEval.lean) takes the x86-64
  CHECKSIG helper's false output through the locking interpreter's
  return. It releases the key, skips the empty signature and leaves
  one empty item for the verifier to inspect.
* [nullReturn_of_weight](X86/VerifyNullPublic.lean) proves
  rejection for OP_0 and one nonempty key push on x86-64 Core.
  Every permitted reply ends at the original caller.
  `existsNullReturn_of_weight` exhibits the return with RAX zero,
  its saved registers and error 2 on a hash match or 11 otherwise.
* [NullBuiltPush.findReturn](X86/VerifyNullFindReturn.lean)
  follows the x86-64 `FindAndDelete` call for OP_0 through its
  return. It finds no match at any of the five token boundaries,
  retains all 25 bytes and confines writes to the search frame.
  The key hash can contain zero bytes.
* [NullBuiltPush.post](X86/VerifyNullHelperReturn.lean) returns
  to the x86-64 locking interpreter with a false signature result,
  `RAX = 1` and both original input slots. It starts from the
  matching OP_0 path and requires a `FindAndDelete` return with
  zero removals, its write bounds and the original script length.
* [NullEncodingReady.checkBoth](X86/VerifyNullEncoded.lean)
  preserves both x86-64 stack slots through the encoding calls.
  [NullEncoded.enterMethod](X86/VerifyNullMethodCall.lean) follows
  the checker pointer to the linked method.
  [NullMethod.returnFalse](X86/VerifyNullMethodReturn.lean)
  returns zero for an empty signature and any key of 1 to 520
  bytes. The caller's success byte remains one.
* [NullBuiltPush.encodingReady](X86/VerifyNullEncodingReady.lean)
  takes a `FindAndDelete` return with zero removals and its memory
  bounds to the x86-64 signature encoding call.
  [NullEncodingReady.passed](X86/VerifyNullSignaturePassed.lean)
  accepts the empty slot with either setting of `DERSIG`.
  [NullSignaturePassed.checkKey](X86/VerifyNullEncodingKey.lean)
  checks the second slot with the same flags and returns one to
  `EvalChecksig` at offset 685.
* [Backup.existsNullPush](X86/VerifyNullConstructed.lean) follows the
  matching x86-64 OP_0 spend into CHECKSIG and through the signature
  builder. Its search pattern contains just OP_0. The original 25-byte
  locking script survives the call. [Signature.countEmpty](X86/EvalSignatureEmpty.lean)
  skips the payload loop when the two endpoints coincide.
* [NullRejected.finish](X86/VerifyNullReturn.lean) returns zero and
  status 11 to the caller on the x86-64 OP_0 mismatch path. The verifier
  releases each live key and its array, skips the empty signature and
  restores the caller's registers.
* [Backup.verifyNullCommitment](X86/VerifyNullVerifyPath.lean)
  follows both EQUALVERIFY exits in x86-64 Bitcoin Core for every
  permitted comparison reply. A [reached execution](X86/VerifyNullWitness.lean)
  either returns to the verifier with status 11 or enters CHECKSIG
  with the original flag word, key, checker and empty signature.
* [Backup.compareNullCommitment](X86/VerifyNullComparePath.lean)
  follows x86-64 Bitcoin Core through the 20-byte literal push and
  EQUALVERIFY comparison for every permitted reply. The [reached
  comparison](X86/VerifyNullPrefix.lean) records hash equality in
  `R13B` after both operand releases, with the empty signature and
  key still on the stack.
* [Backup.stackHashNull](X86/VerifyNullHashComplete.lean) follows
  x86-64 Bitcoin Core through DUP and HASH160 with an empty signature.
  [NullDigested.publish](X86/VerifyNullPublish.lean) preserves the
  two original slots and writes the key digest into the third.
* [Backup.lockingNull](X86/VerifyNullLock.lean) follows x86-64
  Bitcoin Core from `VerifyScript` through `OP_0` and a nonempty
  key push to the locking `EvalScript` call. [The first interpreter](X86/EvalInitialPushed.lean)
  returns two headers and one payload. [The P2SH copy](X86/VerifyCopyNull.lean)
  skips the empty payload without reading address zero.
* [StackItems.Backed](Core/StackItemsBacked.lean) lets an empty
  vector occupy one slot in Bitcoin Core's stack. Its data pointer
  is null. Every nonempty vector owns a separate buffer.
  [Backed.appendWithArray](Core/StackItemsBacking.lean) preserves
  the empty slots when Core appends a key. [Backed.head](Core/StackItemsBackedFrame.lean)
  proves that the first nonempty payload, when it heads the stack,
  lies outside the remaining payloads.
* [FlaggedConstructors.agree_go_emptySignature_of_weight](Spend/KeyHashEmptyObserved.lean)
  proves that both btcd callers reject an unlocking script consisting
  of `OP_0` and one complete nonempty key push. The independent
  [Script decision](Spend/KeyHashEmptySignature.lean) is false for
  every such selected P2PKH input. [EmptySignaturePush](Spend/EmptySignaturePush.lean)
  proves why the two nonempty pushes in the earlier theorem exclude
  this encoding. [The branch proof](Spend/KeyHashEmptyAgreement.lean)
  keeps all permitted scratch choices.
* [FlaggedConstructors.agree_go_keyHash_of_weight](Spend/KeyHashGoObserved.lean)
  proves that both btcd callers return the Script verdict for the
  selected P2PKH input with two nonempty pushes. The statement
  includes every branch from an unexpected witness through key
  mismatch, strict DER rejection, parser failure and both signing
  paths. [The branch proof](Spend/KeyHashGoAgreement.lean) keeps
  every permitted scratch choice. The public witness supplies the
  actual return address and error registers on each machine.
* [Consensus flag words](Spend/ConsensusFlags.lean) give the
  separate btcd and Core masks for the seven switches. The
  [one-item witness examples](Spend/LegacyHashUnexpected.lean)
  prove the Script verdict with and without strict DER.
* [LegacyHashExample.lax_go_returns](Spend/LegacyHashLaxGo.lean)
  checks the two btcd returns with four 520-byte signatures.
  The independent [flag rule](Spend/LegacyHashLaxVerdicts.lean)
  rejects both otherwise valid signatures when DERSIG is set.
* [LegacyHashExample.mode_returns](Spend/LegacyHashModeFour.lean)
  checks all four successful public returns on eight signed methods.
  A zero scalar with method 0x83 gives four rejections at the
  same selected index.
* [KeyHashFixture.agree_two_push_go_of_weight](Spend/KeyHashTwoPushGo.lean)
  covers both btcd callers for every twenty-byte P2PKH commitment
  and two nonempty data pushes, including mismatches at EQUALVERIFY.
* [KeyHashFixture.twoPushPaths_of_weight](Spend/KeyHashTwoPushPaths.lean)
  handles both early key failures for all four targets. A signing proof
  only needs to handle matching keys with a recognized tag and length.
* [KeyHashFixture.agree_p2pkh_four_of_weight](Spend/KeyHashLaxFour.lean)
  covers two complete nonempty pushes and any twenty-byte P2PKH
  commitment with clear flags. All four caller states report the
  selected input's Script verdict, including malformed encodings.
  [Four 520-byte signatures](Spend/LegacyHashLaxFour.lean) exercise
  both signing branches and two distinct failures.
* [KeyHashFixture.agree_two_push_four_of_weight](Spend/KeyHashTwoPushFour.lean)
  covers all legacy hash bytes on two nonempty pushes with clear
  flags. A matching parsed key and nonempty signature body require
  strict DER. Both btcd errors, both Core statuses and all four
  verdicts come from the same selected transaction input.
* [KeyHashFixture.agree_all_two_push_four_of_weight](Spend/KeyHashTwoPushAll.lean)
  and [the missing-output SINGLE theorem](Spend/KeyHashTwoPushSingle.lean)
  cover every key and commitment. Only a matching parsed key with
  a nonempty DER body requires a strict signature encoding.
* [KeyHashFixture.agree_all_pair_core_of_weight](Spend/KeyHashAllCoreAgreement.lean)
  proves that both Core binaries return the independent Script
  verdict on the same parsed SIGHASH_ALL input with flags clear.
  [The return states](Spend/KeyHashAllCore.lean) agree on the
  Boolean and error code and restore both callers.
* [KeyHashFixture.agree_single_pair_four_of_weight](Spend/KeyHashPairAgreement.lean)
  proves that both btcd and Core return `scriptCheck` on both targets.
  The input has two unlocking pushes, a matching parsed key, two
  full-width signature fields and no output at the SINGLE index.
  With flags clear and faithful representations of parsed objects,
  the [returned registers and errors](Spend/KeyHashPairReadbacks.lean)
  agree for either verdict. [Two spends](Spend/LegacyHashPairFour.lean)
  exhibit both outcomes with the same key hash.
* [KeyHashFixture.reject_all_four_of_weight](Spend/KeyHashAllRejections.lean)
  proves the four public rejections for a matching recognized key
  that fails SEC1 parsing or a method-one push with no DER body.
  [Both examples](Spend/LegacyHashAllRejectedFour.lean) report
  non-nil Go errors and zero Core results with status two.
* [KeyHashFixture.reject_single_four_of_weight](Spend/KeyHashSingleRejections.lean)
  proves four public rejections for a matching key of recognized
  shape and a missing SINGLE output. The key fails SEC1 parsing or
  the signature has no bytes before the hash method.
  [Both examples](Spend/LegacyHashRejectedFour.lean) include the
  returned error observations.
* [Two strict signatures](Spend/LegacyHashShort.lean) cover sign
  padding and one-byte integers. The
  [independent Script check](Spend/LegacyHashShortVerdict.lean)
  accepts the high-S partner with flags clear and rejects the
  pair of ones after both fields parse.
* [Eight legacy signatures](Spend/LegacyHashModeFields.lean) spend
  input two of the same four-output template. The independent Script
  check accepts ALL, NONE and SINGLE, each with and without
  ANYONECANPAY, plus method bytes 0x00 and 0xff.
* [Spend.scriptCheck_keyHashFlags](Spend/KeyHashFlags.lean)
  reduces the independent two-push P2PKH check to its clear-flags
  result, strict DER when required, and an empty witness when required.
* [Two ordinary P2PKH spends](Spend/LegacyHashAll.lean) change one
  unlocking byte. The three inputs and one output give the same
  172-byte signing preimage and double SHA-256. Both signatures
  [parse](Spend/LegacyHashAllFields.lean), and the independent
  [Script checks](Spend/LegacyHashAllVerdict.lean) give opposite
  results with SIGHASH_ALL and clear flags.
* [Four strict DER examples](Spend/LegacyHashBadScalar.lean) use
  two zeros, a padded group order and either order of a 33-byte
  significant value with one. All four [fail Script](Spend/LegacyHashBadVerdict.lean)
  at input two on the same 172-byte message.
* [KeyHashFixture.reject_bad_shape_four_of_weight](Spend/KeyHashBadShape.lean)
  proves that all four callers and `scriptCheck` reject a matching
  P2PKH key whose length disagrees with its tag. It assumes clear
  flags, two nonempty pushes and a block within the weight limit.
* [KeyHashFixture.reject_four_of_weight](Spend/KeyHashRejections.lean)
  proves all four public rejections and agreement with `scriptCheck`
  for two nonempty unlocking pushes and a mismatching P2PKH key.
* [KeyHashFixture.comparisons_four_of_weight](Spend/KeyHashComparisons.lean)
  checks the same comparison on the two btcd stacks and in both Core
  registers. The bit is true exactly when the selected key hashes to
  the commitment in the spent coin.
* [KeyHashFixture.hashStacks_four_of_weight](Spend/KeyHashStacks.lean)
  checks all four reached stacks for the same selected input. Both
  Core callers retain HASH160 of the key and its pending commitment.
  Both btcd callers encode their comparison as the same Script Boolean.
* [KeyHashFixture.hashPairs_four_of_weight](Spend/KeyHashResults.lean)
  reads HASH160 of the selected public key and the committed bytes
  from all four machine states. Comparing the 20 bytes on any path
  gives the same equality test. Both Core callers still need to move
  the digest from the local vector onto the stack.
* [KeyHashFixture.hashCalls_four_of_weight](Spend/KeyHashDigest.lean)
  reads both btcd Sum result slices as the same HASH160 and reaches
  both Core SHA-256 constructors with the copied key.
* [KeyHashFixture.handlers_four_of_weight](Spend/KeyHashHandlers.lean)
  reaches the four linked OP_HASH160 handlers with the same
  signature and duplicated key from the selected input.
* [KeyHashFixture.reach_four_of_weight](Spend/KeyHashFour.lean)
  checks the two unlocking pushes and first locking dispatch for
  the same P2PKH input on all four binaries. The [examples](Spend/KeyHashBoundary.lean)
  include two maximum-size PUSHDATA4 pushes.
* [DupFixture.agree_four_of_weight](Spend/DupFour.lean) proves
  all four verdicts for a selected unlocking push followed by
  OP_DUP with flags clear. The [closed cases](Spend/DupBoundary.lean)
  select the last of three inputs and check acceptance of one and
  rejection of a 520-byte negative zero.
* [DupFixture.agree_of_weight](Spend/DupSpends.lean) supplies both
  checked btcd returns when the selected input pushes 1 to 520 bytes
  and the spent script is OP_DUP. The machine and Script flags are zero.
* [Spend.PushSequence.keyCapacity](Spend/KeySpace.lean) proves
  that the second push in a complete two-push script has exactly
  enough capacity for its public key bytes.
* [Spend.PushSequence.signatureSpace](Spend/SignatureSpace.lean)
  proves that the first slice of a two-push script holds the signature.
  Removing its final hash-type byte stays within the same capacity.
* [Spend.keyHashParses](Spend/KeyHash.lean) checks the 25-byte
  P2PKH program for any 20-byte hash. Two unlocking pushes of
  1 to 520 bytes each fit in 1,050 bytes under every push encoding.
* [LegacySigning.keyHash_digest](Spend/LegacySigning.lean)
  uses the transaction codec to prove the exact legacy signing
  preimage and digest outside missing-output SINGLE. The
  [output projection](Spend/LegacyOutputs.lean) blanks only
  the prefix before the selected SINGLE output.
* [TxCopy.Prefix.next](Spend/TxCopyPrefix.lean) extends an ordered
  vector after a record copy and pointer store. The
  [typed reads](Spend/TxCopyView.lean) recover each original record
  and its script header in the corresponding slot.
* [TxFixture.BodyAt.sameHeader](Spend/TxCopyHeader.lean)
  identifies every header word in two views of the same transaction.
* [TxCopy.OutputPass.next](Spend/TxCopyOutputs.lean) checks the effect
  of each blanked SINGLE output. The [output readback](Spend/TxCopyOutputSigning.lean)
  gives the exact signing bytes in every ordinary mode.
* [Spend.PushSequence.signaturePush](Spend/SignaturePush.lean)
  splits the new signature push used by legacy FindAndDelete into
  a one-, two- or three-byte header and the entire original payload.
  The reader gets one token in 2 to 523 bytes even if the unlocking
  script used a longer encoding.
* [Spend.scriptCheck_dup](Spend/Dup.lean) checks OP_DUP after
  a sequence of unlocking pushes. A true top needs one more
  slot and no unexpected witness.
* [TxCopy.Buffers](Spend/TxBuffers.lean) separates the two pointer
  tables and two record arrays from one another and prior permissions.
  [Each grant](Spend/TxAllocation.lean) adds only the requested data bytes.
* [TxRecord.inputsAt and outputsAt](Spend/TxRecordArray.lean)
  recover the stripped transaction fields from installed btcd records.
  [TxLimits.of_weight](Spend/TxLimits.lean) bounds both record counts
  and both script byte totals for each transaction in a valid-weight block.
* [Spend.scriptCheck_splitPushes](Spend/SplitPush.lean) proves that
  the main stack crosses from scriptSig to scriptPubKey in the
  independent interpreter. The byte limits apply separately.
  The depth limit applies to both sets of pushes together.
* [Spend.agree_pushSequence](Spend/SequenceAgreement.lean) proves
  all four verdicts agree with `scriptCheck` for an empty scriptSig
  and one to 1,000 nonempty data pushes within the script size limit.
* [Spend.agree_pair](Spend/PairAgreement.lean) proves all four
  verdicts equal `scriptCheck` for an empty scriptSig and two
  nonempty pushes. Only the second payload determines stack truth.
* [Spend.agree_payload](Spend/PayloadAgreement.lean) proves the
  four verdicts equal scriptCheck for an empty scriptSig and one
  complete data push of one to 520 bytes. A false item or an
  unexpected witness rejects. The theorem retains the distinct
  paths to rejection and each machine's caller guarantees.
* [Spend.agree_numberSuffix](Spend/NumberSuffixAgreement.lean)
  proves the same four-way acceptance with up to 201 following
  OP_NOPs. All four entries use the same positive opcode and count.
* [Spend.agree_zeroOverLimit](Spend/ZeroOverLimitAgreement.lean)
  and [Spend.agree_numberOverLimit](Spend/NumberOverLimitAgreement.lean)
  prove four-way rejection for an empty scriptSig and OP_0 or
  OP_1 through OP_16 followed by exactly 202 OP_NOPs.
* [Spend.agree_numberSuffixUnexpected](Spend/NumberSuffixUnexpected.lean)
  proves four-way rejection with WITNESS and P2SH on, a nonempty
  witness, an empty scriptSig and OP_1 through OP_16 followed by
  zero through 201 OP_NOPs.
* [Spend.agree_numberSuffixAbsent](Spend/NumberSuffixAbsent.lean)
  proves four-way acceptance with the same flags and scripts when
  the selected witness is empty. Both btcd constructors check the
  witness before passing the returned engine to Execute.
* [Spend.scriptCheck_zeroOverLimit and scriptCheck_numberOverLimit](Spend/ZeroNops.lean)
  prove that the independent evaluator rejects OP_0 through OP_16
  followed by 202 OP_NOPs. The operation count fails before the
  truth or witness check.
* [RV64.EngineWitness.agrees](RV64/EngineWitnessAgreement.lean) constructs
  one btcd entry for [the three-input OP_1 example](Spend/PositiveExample.lean).
  The checked constructor and Execute return the independent verdict
  at index zero with all flags off. [dropReadbacks](RV64/EngineWitnessPositive.lean)
  checks the type size and message used by the ignored error conversion.
* [X86.EngineWitness.agrees](X86/EngineWitnessPositive.lean) applies
  the x86-64 constructor and Execute proof to that same input. The
  concrete responder honors both return links and the Go calling
  convention. The reached conversion sees the same error message.
* The [RV64](RV64/EngineWitnessZeroReadback.lean) and
  [x86-64](X86/EngineWitnessZeroReadback.lean) rejection examples
  supply the initial states and runtime replies for an empty
  scriptSig spending OP_0 OP_NOP. Both check the messages for
  errors 28 and 10 at their respective conversion calls.
* [X86.Verify.SequencePool.Supply.added](X86/VerifySequencePoolInsert.lean)
  protects the next allocation index and resolved copy target
  across each insertion.
* [X86.Verify.SequencePool.runtime](X86/VerifySequencePoolRuntime.lean)
  supplies the allocation, copy and release replies for both
  stack depth branches.
* [X86.Verify.SequencePool.entry and entryLimit](X86/VerifySequencePool.lean)
  discharge both x86-64 verifier entries using the common script
  and pool bounds.
* [X86.Verify.SequencePool.Witness.entry](X86/VerifySequencePoolWitness.lean)
  checks the x86-64 verifier with witness and P2SH enforcement.
  [entryLimit](X86/VerifySequencePoolWitness.lean) covers the first excess push.
* [X86.Verify.SplitReady.push](X86/VerifySplitPrior.lean)
  returns from the second interpreter with the unlocking item
  and locking payload in the same two-slot allocation.
* [X86.Verify.reachSplitPush](X86/VerifySplitEntry.lean)
  starts the locking interpreter with the copied unlocking bytes,
  the saved caller and a readable locking script when flags are off.
* [X86.VerifySequenceExample.readbacks](X86/VerifySequenceExample.lean)
  checks both copied bytes and the 48-byte array through the
  general verifier loop. The caller sees RAX equal to one and
  status zero after releasing both payloads and the array.
* [X86.VerifyPairExample.readbacks](X86/VerifyPairExample.lean)
  checks the two header addresses, their bytes and the return to
  `0x5000` with RAX set to one and the status cleared.
* [X86.VerifyWitness.agrees](X86/VerifyWitnessAgreement.lean)
  constructs the Core entry for that input and proves the checked
  return agrees with the same specification. The proof models two
  allocations and checks the corresponding sized deletes.
* [Core.SequencePool.Earlier.growth](Core/SequencePoolSpace.lean)
  keeps every previous payload and the old header array separate
  from the new allocation. [reader_fresh](Core/SequencePoolReader.lean)
  places the temporary reader outside those regions.
* [RV64.VerifySequencePool.dupRuntime](RV64/VerifyDupPoolRuntime.lean)
  supplies the temporary, both copies, growth and deletion after a
  single unlocking push. The [dispatch table](RV64/VerifyDupTableFixture.lean)
  stays mapped across the first interpreter call.
* [RV64.VerifySequencePool.splitRuntime](RV64/VerifySplitPoolRuntime.lean)
  obtains the first header and payload addresses from the unlocking
  return. The checked growth request determines the old depth.
* [RV64.VerifySequencePool.insertion](RV64/VerifySequencePoolSpace.lean)
  supplies the reached allocation calls for both spare and
  growing arrays. [moves](RV64/VerifySequencePoolService.lean)
  copies the requested bytes from a snapshot.
* [RV64.VerifySequencePool.reached](RV64/VerifySequencePoolHistory.lean)
  recovers the next free slot from the checked history.
  [runtime and excess](RV64/VerifySequencePoolRuntime.lean)
  supply every required service on both branches.
* [RV64.VerifySequenceFixture.entry and entryLimit](RV64/VerifySequenceFixtureEntry.lean)
  supply the complete verifier entry from the push script and
  its size bounds. The [release loop](RV64/VerifySequenceFixtureRelease.lean)
  uses the full capacity for its final delete.
* [RV64.VerifySequenceFixture.Witness.entry](RV64/VerifySequenceFixtureWitness.lean)
  checks the RV64 verifier with witness and P2SH enforcement.
  [entryLimit](RV64/VerifySequenceFixtureWitness.lean) covers the first excess push.
* [RV64.VerifyDupFixture.agrees](RV64/VerifyDupFixture.lean)
  supplies both interpreter calls, the live dispatch table and
  the pool for one unlocking push followed by OP_DUP. The
  [verifier](RV64/VerifyDupSpend.lean) tests the duplicate and
  returns the per-input Script verdict after freeing both items.
* [RV64.VerifySplitFixture.agrees](RV64/VerifySplitFixture.lean)
  supplies both scripts, the saved caller, dispatch tables and
  deterministic service calls for one nonempty push per script.
* [RV64.Verify.returns_splitPush](RV64/VerifySplitSpend.lean)
  carries a nonempty unlocking item through the second interpreter
  call and checks the locking payload, both releases and the return
  with flags clear.
* [RV64.VerifySplitFixture.KeyHash.signedAccepted](RV64/VerifyKeyHashPubExamples.lean)
  gives a public RV64 success for the signed third input.
  `invalidRejected` proves error two for the same key and a bad signature.
* [RV64.VerifySplitFixture.KeyHash.reachPublicPair_of_weight](RV64/VerifyKeyHashPubOutcome.lean)
  returns the independent Script verdict from RV64 VerifyScript
  for a matching key, two in-range 32-byte fields and a missing SINGLE output.
* [RV64.VerifySplitFixture.KeyHash.AtResult.accept](RV64/VerifyKeyHashTrueExit.lean)
  follows a true RV64 CHECKSIG byte through the result allocation,
  stack update and locking interpreter return.
* [RV64.VerifySplitFixture.KeyHash.invalidVerified](RV64/VerifyKeyHashPubInvalid.lean)
  follows the parsed but invalid signature to a public RV64 rejection.
  `invalidPublicReturn` supplies the five replies and the final return.
* [RV64.VerifySplitFixture.KeyHash.reachVerifiedPair_of_weight](RV64/VerifyKeyHashPubVerifySingle.lean)
  follows the in-place normalization and verification calls on RV64
  and reads the Script bit at the checker's continuation.
* [RV64.VerifySplitFixture.KeyHash.reachParsedPair_of_weight](RV64/VerifyKeyHashPubPairSingle.lean)
  checks the three parser calls, both full-width scalar copies and the
  RV64 verifier's two actual objects at the DER return.
* [RV64.VerifySplitFixture.KeyHash.rejectSingle_of_weight](RV64/VerifyKeyHashPubWitness.lean)
  proves the RV64 public rejection after a matching key fails SEC1
  parsing or a SINGLE signature has only its method byte.
* [RV64.VerifySplitFixture.KeyHash.CheckerResumed.rejectParse](RV64/VerifyKeyHashPubReject.lean)
  returns zero to the RV64 checker for a failed SEC1 parse or an
  empty DER body after the linked compact initializer.
* [RV64.VerifySplitFixture.KeyHash.CheckerResumed.parse](RV64/VerifyKeyHashPubEnter.lean)
  checks the RV64 verifier prologue and follows all five key tags
  to the SEC1 parser with the exact bytes from the second push.
* [RV64.VerifySplitFixture.KeyHash.CheckerResumed.dispatch](RV64/VerifyKeyHashPubDispatch.lean)
  follows the post-hash checker to the RV64 public key verifier.
  Its three argument pointers give the same expected test.
* [LegacyWriter.reachVersion_of_weight](RV64/VerifyKeyHashWriterReach.lean)
  follows RV64 Core from a selected matching P2PKH spend to the
  version write for every ordinary legacy signing mode. Every
  permitted reply leaves the four signing bytes in the SHA-256
  receiver and reaches the count test.
* [LegacyWriter.versionExamples](RV64/VerifyKeyHashWriterExamples.lean)
  checks both SIGHASH_ALL calls. Each submits version one. Their
  independent Script tests differ before the binary finishes hashing.
* [RV64.VerifySplitFixture.KeyHash.reachSingle_of_weight](RV64/VerifyKeyHashLegacyReached.lean)
  follows RV64 Core through the linked missing-output SINGLE return.
  The three returned operands give the expected clear-flags test.
  The subsequent signature verification still has to execute.
* [LegacyWriter.CompactEntry.run](RV64/VerifyKeyHashWriterCompactRun.lean)
  follows Core's RV64 CompactSize writer from its linked entry to
  its return for every count below 2^32. Each measured SHA write
  adds the selected byte or payload to the same stream. The same proof
  covers calls from the signing frame and the output writer's frame.
* [LegacyWriter.reachCount_of_weight](RV64/VerifyKeyHashWriterCountReach.lean)
  reaches the first input with the version and effective count in the
  receiver. [Both examples](RV64/VerifyKeyHashWriterCountExamples.lean)
  read five bytes from the receiver and three inputs from the stack.
* [Modes.reachPoint_of_weight](RV64/VerifyKeyHashWriterModeReach.lean)
  follows either RV64 Core outpoint path for every regular method.
  The [isolated example](RV64/VerifyKeyHashWriterModeExample.lean)
  writes input two at position zero and retains byte offset 208.
* [LegacyWriter.InputCursor.writePoint](RV64/VerifyKeyHashWriterPointPath.lean)
  writes the previous transaction ID and output number from one
  RV64 Core input. [Both examples](RV64/VerifyKeyHashWriterPointExamples.lean)
  reach the first script test with the same 41 signing bytes.
* [LegacyWriter.AtRow.walk](RV64/VerifyKeyHashWriterRows.lean)
  writes any interval of unselected inputs in RV64 Core.
  [Both examples](RV64/VerifyKeyHashWriterSelectedExamples.lean)
  reach the selected script after 123 bytes of the same preimage.
* [Modes.reachIsolated_of_weight](RV64/VerifyKeyHashWriterModeIsolated.lean)
  writes the single selected RV64 Core input under ANYONECANPAY.
  Its [71-byte example](RV64/VerifyKeyHashWriterModeIsolatedExample.lean)
  reaches the output test at +690.
* [Modes.reachInputs_of_weight](RV64/VerifyKeyHashWriterModeInputs.lean)
  follows all effective RV64 input rows for regular signing methods.
  The [SIGHASH_NONE example](RV64/VerifyKeyHashWriterModeInputsExamples.lean)
  retains 153 bytes at the output decision.
* [LegacyWriter.reachInputs_of_weight](RV64/VerifyKeyHashWriterInputsReach.lean)
  follows RV64 Core through both linked scans of the selected script
  and every input of a method-one spend. [Both examples](RV64/VerifyKeyHashWriterInputsExamples.lean)
  reach the output decision after 153 bytes of the same preimage.
* [Modes.reachOutputCount_of_weight](RV64/VerifyKeyHashWriterModeOutputReach.lean)
  writes the effective output count for each regular method.
  The [examples](RV64/VerifyKeyHashWriterModeOutputExamples.lean)
  reach lock time or the first row with 154 or 72 bytes.
* [LegacyWriter.reachOutputCount_of_weight](RV64/VerifyKeyHashWriterOutputReach.lean)
  follows the loaded RV64 output addresses through the multiply
  and CompactSize call. [Both spends](RV64/VerifyKeyHashWriterOutputExamples.lean)
  return with the same 154 signing bytes and one output to write.
* [Modes.reachOutputs_of_weight](RV64/VerifyKeyHashWriterModeOutputsReach.lean)
  follows each regular RV64 output path up to lock time.
  The [two examples](RV64/VerifyKeyHashWriterModeOutputsExamples.lean)
  reach the same load after 154 bytes for NONE and 182 for in-range SINGLE.
* [LegacyWriter.reachOutputs_of_weight](RV64/VerifyKeyHashWriterOutputsReach.lean)
  follows every original output through the RV64 Core writer and
  back to the loop. [Both examples](RV64/VerifyKeyHashWriterOutputsExamples.lean)
  reach lock time after the first 164 bytes of the same preimage.
* [Modes.reachMessage_of_weight](RV64/VerifyKeyHashWriterModeMessageReach.lean)
  writes the lock time and full saved method for every regular RV64 path.
  The [measured examples](RV64/VerifyKeyHashWriterModeMessageExamples.lean)
  end at digest setup with 90, 162 and 190 signing bytes.
* [LegacyWriter.reachMessage_of_weight](RV64/VerifyKeyHashWriterMessageReach.lean)
  follows RV64 Core through the lock-time and method writes.
  [Both examples](RV64/VerifyKeyHashWriterMessageExamples.lean)
  reach the same 172-byte message. Finishing either receiver
  mathematically gives the expected legacy digest.
* [Modes.reachHash_of_weight](RV64/VerifyKeyHashWriterModeHashReach.lean)
  returns the independent digest to the RV64 checker for every regular
  mode. [All three examples](RV64/VerifyKeyHashWriterModeHashExamples.lean)
  recover the same 32 bytes from the actual returned address as computed
  by the independent signing rule.
* [LegacyWriter.reachHash_of_weight](RV64/VerifyKeyHashWriterHashReach.lean)
  follows Core RV64 through the resolved zero fill, two Finalize
  requests, the linked Reset, the intervening Write and the
  signing return. [Both examples](RV64/VerifyKeyHashWriterHashExamples.lean)
  read the same 32 digest bytes at the returned pointer.
* [Lax.existsRegular_of_weight](RV64/VerifyKeyHashLaxRegularReturn.lean)
  and [Lax.existsSingle_of_weight](RV64/VerifyKeyHashLaxSingle.lean)
  witness the public caller, result and status after the actual
  regular or missing-output digest and the measured lax verifier.
  The corresponding reachability rules cover every admitted reply.
* [Lax.verify](RV64/VerifyKeyHashLaxVerified.lean) proves the
  post-hash verifier bit for each response on an accepted lax DER
  layout, including empty and oversized integers. A concrete run
  witnesses the same scalar and verifier requests.
* [Lax.rejectRegular_of_weight](RV64/VerifyKeyHashLaxRefusal.lean)
  and `Lax.rejectSingle_of_weight` prove rejection on a failed key parse
  or malformed signature under every signing method.
  [Both paths](RV64/VerifyKeyHashLaxRejected.lean) witness the same
  checker, digest and public return.
* [Lax.success](RV64/VerifyKeyHashLaxLayout.lean) identifies both
  RV64 INTEGER slices in the shortened signature, including long-form
  lengths and ignored trailing bytes.
  [Lax.existsRejected](RV64/VerifyKeyHashLaxMalformed.lean) witnesses
  the verifier return on malformed syntax or a failed public key.
* [Strict.reachRegular_of_weight](RV64/VerifyKeyHashStrictRegular.lean)
  ties strict DER, a parsed key and each regular signing mode to
  the clear-flags RV64 public result.
  [Strict.existsRegular_of_weight](RV64/VerifyKeyHashStrictRegularReturn.lean)
  exhibits that state on the same selected input.
  [The examples](RV64/VerifyKeyHashStrictRegularExamples.lean)
  cover opposite ALL results and a zero scalar under method 0x83.
* [LegacyWriter.reachPublicAll_of_weight](RV64/VerifyKeyHashWriterPublicAll.lean)
  follows the ordinary RV64 hash return through the signature check
  and VerifyScript for a matching parsed key and two full-width
  in-range fields with nonzero leading bytes. The [two examples](RV64/VerifyKeyHashWriterPublicExamples.lean)
  return opposite Booleans and the corresponding status words.
* [Modes.reject_of_weight](RV64/VerifyKeyHashWriterModeReject.lean)
  follows a failed key parse or an empty DER body through the regular
  hash and the original RV64 caller. Both [examples](RV64/VerifyKeyHashWriterModeRejectExamples.lean)
  return zero with status two.
* [LegacyWriter.rejectAll_of_weight](RV64/VerifyKeyHashWriterRejectAll.lean)
  proves that an invalid SEC1 key of recognized shape or an empty
  DER body returns false after the full method-one signing path.
  [Both cases](RV64/VerifyKeyHashWriterRejectExamples.lean) have
  actual public returns with status two.
* [Short.reachStrictAll_of_weight and Short.reachStrictSingle_of_weight](RV64/VerifyKeyHashShortStrict.lean)
  derive the scalar lengths from strict DER and successful parsing
  on RV64. The [examples](RV64/VerifyKeyHashShortExamples.lean) check
  acceptance with sign padding and rejection with two one-byte fields.
* [Strict.reachEncodedAll_of_weight and Strict.reachEncodedSingle_of_weight](RV64/VerifyKeyHashStrictEncoded.lean)
  cover all values in a strict DER signature on RV64. The
  [public rejections](RV64/VerifyKeyHashStrictExamples.lean)
  include zero, the group order and an oversized field on either side.
* [RV64.VerifySplitFixture.KeyHash.AtSignatureHash.choose](RV64/VerifyKeyHashLegacyChoice.lean)
  executes the RV64 Core hash prologue and selects the constant
  exactly for SINGLE without an output at the selected input index.
* [RV64.VerifySplitFixture.KeyHash.reachSelected_of_weight](RV64/VerifyKeyHashSelectedReach.lean)
  loads the selected RV64 Core transaction, follows the checker to
  SignatureHash and equates the test on its operands to Script with
  flags clear. The hash and signature check still have to execute.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureHash](RV64/VerifyKeyHashCheckerHashReach.lean)
  follows the one-byte and multi-byte RV64 signature copies,
  removes the trailing mode and reaches the linked SignatureHash call.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureAllocation](RV64/VerifyKeyHashCheckerReach.lean)
  follows a well-sized matching key through the linked RV64 copy,
  both tag tests and the allocation of the signature vector.
* [RV64.VerifySplitFixture.KeyHash.rejectBadShape](RV64/VerifyKeyHashBadShape.lean)
  checks the empty top item after a malformed matching key,
  releases the four-slot array and returns zero with error two.
* [RV64.VerifySplitFixture.KeyHash.rejectKeyEval](RV64/VerifyKeyHashFalseEval.lean)
  checks publication of a null item after key rejection and the
  successful RV64 locking interpreter return with status zero.
* [RV64.VerifySplitFixture.KeyHash.reachFalseSelected](RV64/VerifyKeyHashFalseSelected.lean)
  checks both RV64 sized deletes with their original capacities
  and loads the linked false vector from the stored decision.
* [RV64.VerifySplitFixture.KeyHash.reachFalseResult](RV64/VerifyKeyHashFalseResult.lean)
  checks the RV64 return to EvalScript with a false decision byte,
  a successful operation status and both inputs still on the stack.
* [RV64.VerifySplitFixture.KeyHash.reachBadKey](RV64/VerifyKeyHashBadKey.lean)
  follows CheckECDSASignature through its actual false return for
  any matching key with an unsupported tag or inconsistent length.
* [Bip66.checkOrReturn](RV64/VerifyKeyHashBip66Outcome.lean)
  follows the RV64 encoding decision through the ECDSA call
  or the complete CHECKSIG failure return with error 23.
* [RV64.VerifySplitFixture.KeyHash.reachChecker](RV64/VerifyKeyHashCheckerEntry.lean)
  checks both RV64 encoding returns and the indirect transaction checker
  call with the original signature, key and script code.
* [Bip66.invoke](RV64/VerifyKeyHashBip66Called.lean) checks the
  RV64 encoding call from EvalChecksig for all consensus flags.
  Its [return](RV64/VerifyKeyHashBip66Answer.lean) keeps the prior
  status on success or writes SIG_DER (23) and returns zero.
* [RV64.VerifySplitFixture.KeyHash.reachEncodingSite](RV64/VerifyKeyHashEncodingSite.lean)
  checks cleanup of the signature object on RV64 and recovers both
  relocated methods at the first encoding call.
* [RV64.VerifySplitFixture.KeyHash.reachDeleted](RV64/VerifyKeyHashDeleteReturned.lean)
  returns from RV64 Core signature deletion with the exact count,
  updated script and restored caller registers at the real link.
* [RV64.VerifySplitFixture.KeyHash.reachDeleteScan](RV64/VerifyKeyHashDeleteScanReach.lean)
  computes the independent deletion bytes and count in the temporary
  RV64 result for every matching key and either signature representation.
* [RV64.VerifySplitFixture.KeyHash.reachDeleteTest](RV64/VerifyKeyHashDeleteTestReach.lean)
  reaches the first pattern test in RV64 signature deletion and checks
  copying any retained interval within the 25-byte locking program.
* [RV64.VerifySplitFixture.KeyHash.reachDeleteLoop](RV64/VerifyKeyHashDeleteReach.lean)
  enters RV64 Core's signature deletion loop with both scripts, the first
  uncopied byte and the next token boundary at offset zero.
* [RV64.VerifySplitFixture.KeyHash.reachSignaturePush](RV64/VerifyKeyHashPushReach.lean)
  constructs the canonical signature push on RV64 Core for every matching
  pair and every signature length from 1 to 520.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureGrowth](RV64/VerifyKeyHashGrowthReach.lean)
  returns from RV64 Core's storage growth for signatures of 28 to 520 bytes,
  with the header copied into the new allocation.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureInline](RV64/VerifyKeyHashInlineReach.lean)
  returns from the RV64 builder for all 1 to 27 byte signatures with the
  canonical push, both inputs and the original locking script.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureCapacity](RV64/VerifyKeyHashCapacityReach.lean)
  derives the RV64 storage decision from the canonical push length.
  Payloads through 27 bytes fit inline, and longer ones need growth.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureHeader](RV64/VerifyKeyHashHeaderReach.lean)
  checks all three RV64 signature push headers up to the payload entry,
  including the second nested call or two-byte write.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureMarker](RV64/VerifyKeyHashMarkerReach.lean)
  checks the empty suffix move and the nested RV64 insertion return
  with the first byte of the canonical signature push in the inline object.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureInsert](RV64/VerifyKeyHashInsertReach.lean)
  checks the first RV64 insertion against the independently encoded
  signature, including both transitions between header widths.
* [RV64.VerifySplitFixture.KeyHash.reachSignatureBuilder](RV64/VerifyKeyHashBuilderReach.lean)
  checks the linked RV64 signature helper through the call that builds
  the push for deletion. The full script and both input vectors survive.
* [RV64.VerifySplitFixture.KeyHash.reachBoundSigCall](RV64/VerifyKeyHashBound.lean)
  recovers the full script range, clear flags, base version, execution
  record and checker pointer from the RV64 verifier. The comparison
  and hash contracts also admit a concrete call.
* [Bip66.returns](RV64/VerifyKeyHashBip66Result.lean) proves that
  Core's RV64 strict encoding helper returns the BIP66 bit for
  every readable signature vector in its input range. On nonempty
  vectors, `returns_strict` tests every byte preceding the method.
* [RV64.VerifySplitFixture.KeyHash.reachSigCall](RV64/VerifyKeyHashSignature.lean)
  checks the RV64 Core EvalChecksig call, including both vector
  readbacks, the register and stack arguments and return link.
* [RV64.VerifySplitFixture.KeyHash.reachCheckSig](RV64/VerifyKeyHashCheckSig.lean)
  reaches the RV64 Core CHECKSIG handler with the original two
  unlocking items after releasing the true Boolean.
* [RV64.VerifySplitFixture.KeyHash.reject](RV64/VerifyKeyHashReject.lean)
  returns false from RV64 Core VerifyScript on a mismatching P2PKH
  commitment with status 11 and the caller registers restored.
* [RV64.VerifySplitFixture.KeyHash.failComparison](RV64/VerifyKeyHashFailureEval.lean)
  checks RV64 Core status 11, reader destruction and the false return to
  VerifyScript on every mismatch.
* [RV64.VerifySplitFixture.KeyHash.branchCaller](RV64/VerifyKeyHashDecisionFrame.lean)
  retains the RV64 locking call, the saved P2SH selector, the empty backup,
  both sets of saved registers and the linked canary across both branches.
* [RV64.VerifySplitFixture.KeyHash.branchBoolean](RV64/VerifyKeyHashBooleanDecision.lean)
  publishes the selected result, reloads the saved opcode and tests the
  comparison bit to reach popstack or the EQUALVERIFY error block.
* [RV64.VerifySplitFixture.KeyHash.fillBoolean](RV64/VerifyKeyHashBooleanFilled.lean)
  initializes the RV64 result header and copies the true byte only on a match.
  Both paths preserve the inverse of three required for the next depth check.
* [RV64.VerifySplitFixture.KeyHash.prepareBoolean](RV64/VerifyKeyHashPrepareBoolean.lean)
  selects the linked static Boolean object and clears the new header.
  Only a match reaches operator new, requesting a single byte.
* [RV64.VerifySplitFixture.KeyHash.afterOperands](RV64/VerifyKeyHashAfterOperands.lean)
  releases the two 20-byte operands in order, leaving the actual
  signature and key in the original array for either outcome.
* [RV64.VerifySplitFixture.KeyHash.compareCommitment](RV64/VerifyKeyHashCompared.lean)
  follows both operand loads, the resolved memcmp call and the linked
  zero test. For each permitted reply the bit agrees with equality of
  the digest and the commitment before either operand is removed.
* [RV64.VerifySplitFixture.KeyHash.equalEntry](RV64/VerifyKeyHashEqualEntry.lean)
  reads OP_EQUALVERIFY from the selected script and reaches its handler
  with the original 20-byte operands and three operations charged.
* [RV64.VerifySplitFixture.KeyHash.pushCommitment](RV64/VerifyKeyHashPushCommitment.lean)
  puts the selected commitment immediately above the key digest in
  the last free slot, retaining the two original unlocking items.
* [RV64.VerifySplitFixture.KeyHash.readCommitment](RV64/VerifyKeyHashReadCommitment.lean)
  follows the linked reader through its return to Core with the actual
  twenty commitment bytes and the cursor on OP_EQUALVERIFY.
* [RV64.VerifySplitFixture.KeyHash.commitmentSupply](RV64/VerifyKeyHashSpare.lean)
  proves that Core can allocate the commitment reader and the fourth
  payload with the same private index left by the duplicate and hash.
* [RV64.VerifySplitFixture.KeyHash.reachCommitment](RV64/VerifyKeyHashCommitment.lean)
  checks the depth test and advances to the commitment push with the
  signature, key and digest on the main stack. The alternate stack
  is empty and two operations have been charged.
* [RV64.VerifySplitFixture.KeyHash.stackResult](RV64/VerifyKeyHashStacked.lean)
  returns to the depth check with the original signature, public key
  and HASH160 of that key in three owned slots. The caller has freed
  the separate temporary vector.
* [RV64.VerifySplitFixture.KeyHash.copyResult](RV64/VerifyKeyHashCopied.lean)
  checks the linked memmove stub and the twenty-byte copy into
  the third payload slot. The caller still has to advance both ends.
* [RV64.VerifySplitFixture.KeyHash.allocateResult](RV64/VerifyKeyHashAllocate.lean)
  checks that the freed payload slot supplies twenty fresh bytes for
  the digest, even when the original key occupied just one byte.
* [RV64.VerifySplitFixture.KeyHash.dropCopy](RV64/VerifyKeyHashDrop.lean)
  checks that the interpreter pops the copied key and calls sized
  delete with its original allocation and exact capacity.
* [RV64.VerifySplitFixture.KeyHash.hashReturned](RV64/VerifyKeyHashReturned.lean)
  proves that Core's local vector contains the selected key's
  HASH160 after both hash constructors and four method responses.
  The three original stack items remain intact at the return site.
* [RV64.VerifySplitFixture.KeyHash.callRipemd](RV64/VerifyKeyHashRipemd.lean)
  follows both SHA-256 responses to the RIPEMD-160 constructor.
  Its next input is the SHA-256 digest of the selected key.
* [RV64.VerifySplitFixture.KeyHash.callWrite](RV64/VerifyKeyHashWrite.lean)
  checks the SHA-256 constructor through its return and reaches
  Write with the copied key, eight initial words and zero count.
* [RV64.VerifySplitFixture.KeyHash.shaPrologueAt](RV64/VerifyKeyHashShaPrologue.lean),
  [shaStoresAt](RV64/VerifyKeyHashShaWords.lean) and
  [shaReturnAt](RV64/VerifyKeyHashShaReturn.lean) execute the same
  linked constructor for each accessible frame and receiver. The caller
  supplies the canary equality and return address alignment.
* [RV64.VerifySplitFixture.KeyHash.callSha](RV64/VerifyKeyHashShaCall.lean)
  reaches the linked SHA-256 constructor with 13 cleared words,
  a readable key, all six executable hash images and the original
  stack guard.
* [RV64.VerifySplitFixture.KeyHash.beginSha](RV64/VerifyKeyHashSha.lean)
  reaches SHA-256 setup after the first byte store and the 19-byte
  memset. All 20 bytes are zero, with three live stack entries and
  the unread locking script intact.
* [RV64.VerifySplitFixture.KeyHash.acquire](RV64/VerifyKeyHashDigest.lean)
  reaches operator new from OP_HASH160 and obtains 20 bytes
  disjoint from all three payloads and their stack array.
* [RV64.VerifySplitFixture.KeyHash.enterHash](RV64/VerifyKeyHashEnter.lean)
  reaches OP_HASH160 with the signature, two independent keys,
  two charged operations and the 23 remaining script bytes.
* [RV64.VerifySplitFixture.KeyHash.duplicate](RV64/VerifyKeyHashCopy.lean)
  grows the two-slot array to four and reaches the next iteration
  with the signature and two keys in separate buffers.
* [Flagged.first_of_weight](RV64/VerifyUnlockFlagSelected.lean)
  checks the first RV64 EvalScript return for two data pushes
  under every consensus word. The flags, selected witness
  emptiness, transaction, input index and both items survive.
* [Flagged.lock_of_weight](RV64/VerifyBackupSelected.lean) follows
  the P2SH bit into the locking call. With the bit set, the saved
  stack owns a separate copy of both pushes. With it clear, the
  saved stack stays empty.
* [Flagged.hash_of_weight](RV64/VerifyBackupHashSelected.lean) runs
  OP_DUP and dispatches OP_HASH160 with the original flag word.
* [Flagged.digest_of_weight](RV64/VerifyBackupSelectedDigest.lean)
  checks the third stack slot at EvalScript +372. It holds HASH160
  of the public key. The saved stack, selected witness emptiness,
  transaction body and input index survive all four hash calls.
* [Flagged.compare_of_weight](RV64/VerifyBackupSelectedCompare.lean)
  follows that same RV64 caller through the 20-byte push and
  OP_EQUALVERIFY. Both operands come from its stack. Every permitted
  comparison reply sets the equality bit in s0 for the selected
  input and preserves its flags, saved stack, witness emptiness,
  transaction body and index.
* [Flagged.decision_of_weight](RV64/VerifyBackupSelectedDecision.lean)
  consumes the two compared operands and installs the Boolean result.
  The saved stack and input selected by the caller survive the updates.
* [Flagged.rejectCommitment_of_weight](RV64/VerifyBackupRejectWeight.lean)
  follows a mismatch through both cleanup paths. Core releases the
  active reader and its saved stack and returns zero with error 11.
* [FlaggedConstructors.agree_mismatch_four_of_weight](Spend/KeyHashFlagMismatchFour.lean)
  proves that btcd and Core on RV64 and x86-64 all reject a wrong
  public key hash. The transaction belongs to a weight-bounded block,
  its coins are in input order, and scriptSig pushes a signature and
  a public key. WITNESS requires P2SH. The theorem supplies a return
  state for each binary and keeps the path for every permitted reply.
* [Flagged.encoding_of_weight](RV64/VerifyBackupSelectedEncoding.lean)
  follows a matching key through CHECKSIG on RV64. The consensus
  flags in the original call select the DER check. The helper either
  returns SIG_DER or dispatches to the virtual ECDSA checker.
* [Flagged.existsPairReturn_of_weight](RV64/VerifyBackupPairPublic.lean)
  proves that the RV64 Core caller receives the selected P2PKH
  verdict at its original return address with its saved registers
  restored. The status word records the first failed check.
  [Flagged.shapeReturn_of_weight](RV64/VerifyBackupShapeReturn.lean)
  rejects a key with the wrong length or tag before hashing the
  transaction. [Flagged.signedReturn_of_weight](RV64/VerifyBackupSignedReturn.lean)
  carries the parser or verifier reply through CHECKSIG, the final
  stack test and the witness check.
* [Flagged.existsMethodHash_of_weight](RV64/VerifyBackupMethodWeight.lean)
  follows the RV64 checker to the selected signature hash call with
  the original input, transaction, flags and method byte.
  [Flagged.reachRegularResult_of_weight](RV64/VerifyBackupRegularResult.lean)
  covers ordinary signing modes.
  [Flagged.reachSingleResult_of_weight](RV64/VerifyBackupSingleResult.lean)
  covers SINGLE with no corresponding output. Both lead to the
  interpreter's decision byte for a matching key of supported shape
  and a signature that passes the active encoding check.
* [Flagged.WriterReturn.trace](RV64/VerifyBackupWriterDigestTrace.lean)
  follows the selected transaction writes through both hash rounds.
  [Flagged.MethodReplies.witness](RV64/VerifyBackupMethodReplies.lean)
  supplies a concrete result for either a parser failure or a
  completed verification, with the caller's witness field intact.
* [Flagged.derReturned_of_weight](RV64/VerifyBackupDerWitness.lean)
  proves that a non-strict signature body under DERSIG leads to a
  public zero return with error 23. It retains all service replies and
  exhibits one execution through the saved and active stack releases.
* [FlaggedConstructors.agree_der_core_of_weight](Spend/KeyHashFlagDerCore.lean)
  pairs the RV64 return with the x86-64 return for the same input.
  Both public error words, result registers and Script agree.
* [FlaggedConstructors.agree_der_four_of_weight](Spend/KeyHashDerFour.lean)
  proves that Script and all four binaries reject a matching P2PKH
  spend when DERSIG is set and the signature body fails strict DER.
  The selected transaction belongs to a weight-bounded block, the
  coins are in input order and scriptSig pushes a signature and a
  key. WITNESS requires P2SH. Both Core calls return SIG_DER (23).
  Both btcd calls return error 63 from `NewEngine` for an unexpected
  witness. Otherwise `Execute` returns the classified signature
  error. The theorem keeps every admitted reply and exhibits a
  return state for each caller.
* [RV64.VerifySplitFixture.KeyHash.reach](RV64/VerifyKeyHashFixture.lean)
  reaches the P2PKH OP_DUP handler with the two unlocking payloads
  in their original slots and all 24 remaining bytes intact.
* [RV64.Verify.MainStack.enterDup](RV64/VerifyUnlockDup.lean)
  dispatches a leading OP_DUP with an occupied stack. At the
  handler entry the count is one and the cursor points to the
  exact remaining bytes of the locking program.
* [RV64.Verify.reachUnlockSequence](RV64/VerifyUnlockSequence.lean)
  carries a nonempty scriptSig of up to 1,000 nonempty pushes into
  the locking interpreter. The main stack retains all occupied
  headers and payloads in their original order.
* [RV64.Verify.reachSplitPush](RV64/VerifySplitEntry.lean)
  carries a single nonempty unlocking push through the two fills
  before the locking call and proves its stack header and bytes.
* [RV64.VerifySequenceExample.readbacks](RV64/VerifySequenceExample.lean)
  checks both copied bytes and the 48-byte array through the
  general verifier loop. The caller sees a0 equal to one and
  status zero after releasing both payloads and the array.
* [RV64.VerifyPairExample.readbacks](RV64/VerifyPairExample.lean)
  checks the two header addresses, their bytes and the return to
  `0x6200` with a0 set to one and the status cleared.
* [RV64.VerifyWitness.agrees](RV64/VerifyWitnessPositive.lean)
  proves the same result on Core RV64. The status changes from the
  initial sentinel to zero and the verifier returns one to the caller.
* [Spend.PositiveExample.agree](Spend/PositiveWitness.lean) supplies
  all four entries to `agree_positive`. All four executions agree with
  `scriptCheck` on this example without hypotheses on the machines.
* [Spend.scriptCheck_zero and Spend.scriptCheck_positive](Spend/Constants.lean)
  give the independent verdicts for constants with an empty scriptSig.
  OP_0 always fails. OP_1 through OP_16 fail exactly when witness
  checking is active and the witness is nonempty.
* [dispatch_offset](Dispatch.lean) relates each mapped four-byte
  displacement to the table bytes at zero bias on both architectures.
  [X86.Eval.jumpNumber](X86/EvalDispatch.lean) proves that the jump
  through RAX reaches the small-number handler for OP_1NEGATE and
  OP_1 through OP_16. `callNumber` and `callMove` check each linked
  call's arguments, stack write and target, including the signed
  number passed to the serializer.
* [X86.Number.returns_small](X86/Number.lean) proves the x86-64
  serializer return for 1 through 16. [Number.request](X86/NumberEntry.lean)
  reaches operator new with size one. [Number.encoded](X86/NumberPayload.lean)
  writes the byte and both vector headers, with the caller receiving
  exactly `ScriptNum.encode`. The serializer checks the TLS canary
  and restores the caller before RET.
* [X86.StackMove.returns_first](X86/StackMove.lean) checks the
  empty stack's [24-byte request](X86/StackMoveEntry.lean).
  [StackMove.insert](X86/StackMoveData.lean) moves all three pointers
  into the first element and clears the source. `Returned.holds`
  preserves the vector's live payload. The shared [frame lemmas](X86/VectorFrame.lean)
  preserve the loaded symbol and disjoint headers across private stores.
* [X86.Eval.Numeric.push](X86/EvalNumeric.lean) composes the linked
  [serializer call](X86/EvalSerialize.lean) and [move call](X86/EvalInsert.lean)
  for OP_1 through OP_16. Two checked returns reuse one link slot.
  The serialized byte remains live across insertion. The temporary
  header is empty, so the branch skips delete and reaches the limit test.
* [X86.Eval.limit](X86/EvalLimit.lean) uses the same division proof as
  RV64 for both 24-byte vector counts. `advance` increments the opcode
  position and branches on the cursor and pending conditionals.
  [X86.Eval.returns_last](X86/EvalSuccess.lean) follows the balanced
  last iteration through the optional status write and [checked return](X86/EvalReturn.lean).
* [X86.Eval.Numeric.returns_push](X86/EvalPushReturn.lean) checks
  the final OP_1 through OP_16 from dispatch to RET. The two helper
  calls preserve the interpreter frame outside the temporary vector.
  Both the new stack element and its byte survive the final writes.
* [X86.Eval.afterRead](X86/EvalAfterRead.lean) checks the active
  base-version branch after a successful read through OP_16.
  `Numeric.returns_afterRead` composes that branch with the final
  positive push through the interpreter return.
* [X86.Eval.firstIteration](X86/EvalFirst.lean) reaches the first
  length load from interpreter entry for nonempty base scripts through
  10,000 bytes. It preserves the caller's saves and return link.
* [X86.Eval.beginLoop](X86/EvalReaderCall.lean) checks the initial
  counters, conditional state and three references. [X86.Eval.readOne](X86/EvalReader.lean)
  checks the linked call and return for OP_0 and all opcodes above
  OP_PUSHDATA4, including the eight-byte link pushed by CALL.
* [X86.Eval.firstToken](X86/EvalProgram.lean) computes the opcode,
  cursor and dispatch fields from the script at entry. The reader
  preserves the saved caller state and the remaining script bytes.
* [X86.Eval.Numeric.Positive.afterRead](X86/EvalPositive.lean) proves
  that the jump table, helper images, thread canary and unallocated
  stack survive the call to the token reader.
* [X86.Eval.Numeric.returns_positive](X86/EvalPositiveReturn.lean)
  follows a single OP_1 through OP_16 from base interpreter entry
  through RET. `Success.refines` identifies the one item in the
  returned stack with the result of `Script.eval`.
* [Eval.jumpNumber](RV64/EvalDispatch.lean) reads the signed relative
  offset from the pinned table. For OP_1NEGATE and OP_1 through OP_16,
  `Eval.callNumber` proves the call passes the signed value and a
  temporary vector to the serializer. `Eval.callMove` checks the next
  call site from the serializer's return PC.
* [Number.returns_small](RV64/Number.lean) covers the linked serializer
  for positive integers 1 through 16. [Entry](RV64/NumberEntry.lean)
  checks the one-byte allocation request and the epilogue.
  [Payload](RV64/NumberPayload.lean) checks the byte, the two sign
  tests and the returned vector against `ScriptNum.encode`. The
  theorem assumes a successful fresh allocation preserving the
  caller's live data.
* [StackMove.returns_first](RV64/StackMove.lean) checks the first
  insertion into a stack with no backing storage.
  [Entry](RV64/StackMoveEntry.lean) checks the loaded vector size
  constants and the 24-byte allocation request. The
  [linked stores](RV64/StackMoveData.lean) transfer the pointers,
  clear the source and publish one element. `Returned.holds` shows
  that the element retains the source's disjoint live payload.
* [StackItems.Owned.withReader](Core/StackItemsBuffer.lean) keeps the
  input buffer live across insertion. `Owned.afterInsert` separates
  it from the new stack so that the next read can replace it.
* [StackItems.Contents.append](Core/StackItemsAppend.lean) preserves
  all prior entries during insertion. [Owned.release](Core/StackItemsRelease.lean)
  separates the first payload from the headers and the remaining data.
* [StackCopy.returns_growth](RV64/StackCopyGrowth.lean) checks
  a nonempty push onto a full array through the linked return.
  All earlier headers move in order. The release can overwrite
  the old allocation without changing the new stack.
* [StackCopy.moveExisting](RV64/StackCopyRelocate.lean) moves each
  old header in order and keeps the inserted element intact.
  [Relocated.advance](Core/Relocated.lean) proves the common frame
  and pointer facts after each destination write.
* [StackCopy.requestDataAt and copyDataAt](RV64/StackCopyData.lean)
  initialize a slot at a given insertion offset. [StackCopy.transferAt](RV64/StackCopyMove.lean)
  copies the payload and preserves both old cursors and the new base.
* [StackCopy.startFull and requestFull](RV64/StackCopyEntry.lean)
  compute the size of a full stack from its two cursors. For a
  depth of one to 1,000 the linked call requests twice as many
  24-byte vector headers.
* [StackCopy.returns_first](RV64/StackCopy.lean) checks insertion
  of an empty byte vector into an unallocated stack. [Entry](RV64/StackCopyEntry.lean)
  checks the size calculation, allocation request and return.
  [The copy](RV64/StackCopyData.lean) leaves the source intact and
  initializes one empty element without a payload allocation.
* [StackCopy.returns_payload](RV64/StackCopyReturn.lean) checks the
  helper from entry to return for a first element of 1 to 520 bytes.
  [StackCopy.allocate](RV64/StackCopyAlloc.lean) records the two
  operator new calls. The [copy](RV64/StackCopyPayload.lean) moves a
  single byte inline. For longer inputs [Memmove.arrives](RV64/Memmove.lean)
  checks the linked stub and [Memmove.invoke](RV64/MemmoveRuntime.lean)
  applies the resolved copy contract. [StackCopy.transfer](RV64/StackCopyMove.lean)
  joins both cases. [StackCopy.returns_copied](RV64/StackCopyPublish.lean)
  checks the element, stack header, guard and saved caller.
* [Eval.Numeric.push](RV64/EvalNumeric.lean) follows OP_1 through
  OP_16 from the dispatch table to the stack limit check. The
  [serializer call](RV64/EvalSerialize.lean) adds one live byte for
  the [insertion call](RV64/EvalInsert.lean) to preserve. The interpreter
  reloads a null pointer and skips deletion. The only stack element
  holds the exact number encoding. The allocator may reuse the 32
  bytes below the insertion helper's frame after serialization.
* [Eval.limit](RV64/EvalLimit.lean) counts elements in both stacks
  and takes the overflow branch exactly when their sum exceeds 1000.
  Each byte distance must fit a signed word. `Eval.advance` checks the
  next cursor and the conditional depth.
* [Eval.returns_last](RV64/EvalSuccess.lean) checks the final balanced
  iteration from the stack limit test through the return. It requires
  a main stack within the limit and no storage to release for the two
  work vectors. [Eval.retire](RV64/EvalReturn.lean) checks the guard
  and restores the caller for both this path and the empty program.
* [Eval.Numeric.returns_push](RV64/EvalPushReturn.lean) joins these
  paths from the dispatch of a final OP_1 through OP_16 to the caller.
  The [frame proof](RV64/EvalPushFrame.lean) preserves the guard,
  return state and cursor across both allocations. The error store
  leaves the one-element stack and its byte intact.
* [Eval.afterRead](RV64/EvalAfterRead.lean) loads the opcode and checks
  the active base-version branch after a successful token read.
  [Eval.Numeric.returns_afterRead](RV64/EvalReadReturn.lean) joins
  this path to the second dispatch entry and returns to the caller
  after a final OP_1 through OP_16.
* [Eval.stepSeparator](RV64/EvalSeparatorStep.lean) follows an active
  base OP_CODESEPARATOR from reader success to the next iteration.
  The [stores](RV64/EvalSeparatorStore.lean), [combined stack test](RV64/EvalSeparatorLimit.lean)
  and [loop advance](RV64/EvalSeparatorNext.lean) agree with the
  [Script step](Spend/Separator.lean) on the operation count, opcode
  number and start of the suffix. [Eval.separatorChecked](RV64/EvalSeparatorChecked.lean)
  also identifies the stack error branch above 1,000 items.
* [Dup.returns_dup](RV64/EvalDupReturn.lean) frees the temporary,
  checks depth two and returns both equal items. The
  [release](RV64/EvalDupDelete.lean) can change freed bytes.
  The [epilogue](RV64/EvalDupFinish.lean) clears the optional
  status and restores the interpreter caller.
* [Dup.invoke](RV64/EvalDupInvoke.lean) runs the interpreter to the
  growth call. [Call.insert](RV64/EvalDupInsert.lean) follows the
  helper through its return. [Call.stored](RV64/EvalDupGrown.lean)
  proves that both new slots contain the original bytes and the
  temporary is still available for deletion.
* [Dup.readHash](RV64/EvalDupRead.lean) reads the next opcode
  from the advanced cursor with one operation already charged.
* [Dup.Prefix.step](RV64/EvalDupStep.lean) follows OP_DUP through
  array growth, temporary deletion and the next iteration with
  the byte cursor, position and charge advanced once.
* [Dup.Prefix.growth](RV64/EvalDupTop.lean) copies the top of any
  full nonempty stack. The growth helper receives a temporary
  with the original bytes. The old array, all payloads and the
  unread suffix remain available.
* [Dup.Temporary.reachGrowth](RV64/EvalDupPath.lean) follows a
  single inherited item through the [allocation](RV64/EvalDupTemporary.lean)
  and [copy](RV64/EvalDupCopy.lean). The [temporary](RV64/EvalDupFilled.lean)
  holds the entire original payload at the linked helper entry.
* [Dup.enter](RV64/EvalDupEntry.lean) reaches the linked OP_DUP
  handler from interpreter entry, with a balanced condition stack
  and the cursor at the end of the single-byte script.
* [Dup.request](RV64/EvalDupRequest.lean) reads the last slot
  and requests its payload size. Core [prepares](RV64/EvalDupPrepare.lean)
  a temporary and [copies](RV64/EvalDupTransfer.lean) one byte
  or requests a longer copy. A full array selects the linked
  [growth helper](RV64/EvalDupGrowCall.lean). The [delete request](RV64/EvalDupRelease.lean)
  uses the temporary's address and capacity.
* [Eval.underflow](RV64/EvalStackHandlers.lean) checks 24 handlers
  for 48 operations that need a main stack item. On an empty vector
  they reach cleanup with false and optional status 17.
  [Eval.returns_underflow](RV64/EvalStackError.lean) checks the first
  read, dispatch, error branch and caller return together.
* [Eval.firstHandler](RV64/EvalFirstHandler.lean) reaches the linked
  handler from the start of the RV64 interpreter for any first byte
  above OP_PUSHDATA4 except OP_CODESEPARATOR. [Eval.returns_invalid](RV64/EvalInvalid.lean)
  uses that result for all six reserved or VERIF bytes and 69 undefined
  bytes through the [status 15 return](RV64/EvalInvalidError.lean).
* [Eval.dispatchOpcode](RV64/EvalOpcode.lean) checks all 256 bytes
  from reader success to the next branch in active RV64 base Script
  with at most 520 data bytes and constant-script-code policy off.
  It proves the count update, error priority, [ordinary routes](RV64/EvalNopRoute.lean)
  and [separate OP_CODESEPARATOR path](RV64/EvalSeparator.lean).
  The opcode remains in a1 and the regular handlers also receive it in a2.
* [Eval.tableTarget](RV64/EvalTable.lean) follows the linked RV64
  selector for bytes 79 through 255. All 108 signed displacements
  and the default branch lead to aligned, executable addresses
  inside EvalScript. [Eval.uncountedTarget](RV64/EvalUncounted.lean)
  starts at the reader return and distinguishes OP_RESERVED from
  OP_1NEGATE and OP_1 through OP_16 in an active base branch.
* [Eval.disabled_iff](RV64/EvalMask.lean) identifies the 15 disabled
  opcodes from Core's mask. [Eval.firstTokenWithMask](RV64/EvalProgram.lean)
  carries the mask from initialization through the linked reader.
  [Eval.returns_disabled](RV64/EvalDisabled.lean) follows the count
  and mask tests through the [status 16 return](RV64/EvalDisabledError.lean)
  and [shared cleanup](RV64/EvalCountError.lean).
* [Eval.charge](RV64/EvalCharge.lean) increments the base Script
  operation count for opcodes above OP_16 and branches to the error
  path on the 202nd. [Eval.nopNext](RV64/EvalNopNext.lean) follows
  an active OP_NOP through the jump table and the combined stack
  check to the next iteration. Only the count word changes in memory.
* [Eval.beginLoop and Eval.callReader](RV64/EvalReaderCall.lean)
  install the three references and reconstruct the script end for
  either prevector layout. [Eval.readOne](RV64/EvalReader.lean)
  executes the linked call and returns with the opcode, advanced
  cursor and empty data vector for OP_0 and bytes above OP_PUSHDATA4.
* [Eval.firstReader](RV64/EvalProgram.lean) recovers the original
  script and end pointer at the first reader call.
  [Eval.vectorAccess](RV64/EvalReaderVector.lean) derives the stack,
  script and output permissions. [Eval.readFailed](RV64/EvalReaderFailed.lean)
  checks the failed cursor advance, invalid opcode and false result.
  [Eval.returns_malformed](RV64/EvalMalformed.lean) follows the
  [error branch](RV64/EvalBadOpcode.lean) through the actual return.
* [Eval.firstToken](RV64/EvalProgram.lean) derives those outputs
  from the script at interpreter entry. [Eval.Numeric.Positive.afterRead](RV64/EvalPositive.lean)
  carries the loaded helpers and constants across initialization.
* [Spend.RunLoop](Spend/Run.lean) composes one-token proofs into
  a finite return for the independent Script interpreter. It uses
  the remaining byte count to prove termination. The final return
  requires a decoded and checked step even when calls are admitted.
* [Eval.readAt](RV64/EvalReadAt.lean) reads a later one-byte token
  from the original script. [Eval.afterNops](RV64/EvalNopPrefix.lean)
  starts at interpreter entry and reads OP_0 or any byte above
  OP_PUSHDATA4 after zero to 201 OP_NOPs. Both counters then equal
  the prefix length. The following bytes can be arbitrary.
* [Eval.returns_nopProgram](RV64/EvalRunNop.lean) instantiates
  the common loop on RV64. The same induction handles a successful
  return, a malformed token and the first excess counted opcode.
* [Eval.Numeric.returns_positive](RV64/EvalPositiveReturn.lean)
  proves the full RV64 interpreter call for a single OP_1 through
  OP_16 with a null stack header. Two successful allocations yield
  the exact encoded number on the stack. The caller regains its
  registers and the interpreter returns true. `Success.refines`
  relates the resulting stack to the independent base evaluator.
* [Eval.Numeric.returns_positiveNops](RV64/EvalPositiveNops.lean)
  checks the same interpreter return after up to 201 OP_NOPs.
  [Eval.returns_overCount](RV64/EvalOverCount.lean) checks rejection
  for 201 OP_NOPs followed by any byte above OP_16. Both results
  agree with the [base evaluator](Spend/Nops.lean).
* [Eval.Payload.first](RV64/EvalPayloadFirst.lean) checks a nonempty
  first push through the reader return. The [reader call](RV64/EvalPayloadRead.lean)
  allocates the exact payload size once and copies the parsed bytes.
  [Payload.ready](RV64/EvalPayloadCall.lean) follows 1 to 520 bytes
  to the stack copy entry with MINIMALDATA off and no initial stack
  allocation. The [live frame](RV64/EvalPayloadFrame.lean) and
  [copy inputs](RV64/EvalPayloadSetup.lean) survive that allocation.
  From the final copy return, [Payload.returns_push](RV64/EvalPayloadPush.lean)
  checks the stack limit, clears the optional status and follows
  [sized delete](RV64/EvalPayloadRelease.lean) through the interpreter
  return.
* [Eval.Payload.returns_excess](RV64/EvalPayloadExcess.lean)
  checks the depth error after publication of the 1,001st item.
  The interpreter releases the reader and returns false with the
  occupied headers still available for destruction.
* [Sequence.returns_splitPush](RV64/EvalSplitReturn.lean)
  executes the locking push with a full stack of 1 to 999 items.
  It releases the original array and reader, then returns the
  original payloads followed by the copied item.
* [Sequence.Position.insert](RV64/EvalPayloadSequenceInsert.lean)
  checks the stack limit against occupied slots while advancing the
  opcode position for the current script. [finishAt](RV64/EvalPayloadSequenceFinish.lean)
  returns the occupied stack even if the counters differ.
* [Eval.Payload.returns_sequence](RV64/EvalPayloadSequence.lean)
  returns the complete ordered main stack after one to 1,000
  pushes and releases the temporary reader at its full capacity.
* [Sequence.linkedResponse](RV64/EvalPayloadSequenceAllocator.lean)
  checks the two allocator saves and the return after a modeled
  successful malloc. [SpareNew](RV64/EvalPayloadSequenceSpill.lean)
  permits those saves while keeping the entire reader, array and
  existing payloads separate from the new allocation.
* [Sequence.Pending](RV64/EvalPayloadSequenceRuntime.lean)
  ties each later request to the next payload after the reached
  prefix. The loop proves the order before invoking the responder.
* [Sequence.Current.read](RV64/EvalPayloadSequenceCurrent.lean)
  consumes one push from the remaining bytes.
  [Current.insert](RV64/EvalPayloadSequenceInsert.lean) appends
  the payload and checks whether the loop continues.
* [Eval.Payload.fullPush](RV64/EvalPayloadFull.lean) checks
  relocation at a full stack. [advancePush](RV64/EvalPayloadFullLoop.lean)
  follows the next opcode or the balanced exit.
* [Eval.Payload.sparePush](RV64/EvalPayloadSpare.lean) inserts
  into the next free slot. `spareLimit` follows the linked
  depth check, including the first excess item.
* [Eval.Payload.returns_pair](RV64/EvalPayloadPairReturn.lean) proves
  the RV64 base interpreter returns both pushes in the evaluator's
  stack order, including when the second payload is shorter.
* [Eval.Payload.returns_single](RV64/EvalPayloadReturn.lean) connects
  those paths from the interpreter entry for a single push of 1 to
  520 bytes. The [stack helper](RV64/EvalPayloadInsert.lean) protects
  the reader allocation until it has copied the data. [Cleanup](RV64/EvalPayloadResume.lean)
  restores the caller and keeps the [stack bytes](RV64/EvalPayloadResult.lean).
  [Payload.freeFrame](RV64/EvalPayloadBuffer.lean) allows sized delete
  to reuse the retired 112-byte copy frame.
  `Success.refines` relates both headers and every byte to the independent
  base evaluator under the same single-token parse.
* [Eval.Payload.secondReader](RV64/EvalPayloadSecond.lean) reaches
  the next linked reader call after a nonempty first push and any
  nonempty suffix. The [loop](RV64/EvalCopyNext.lean) advances one
  opcode position. [Both payloads](RV64/EvalPayloadData.lean), the
  [saved state](RV64/EvalPayloadFollowing.lean) and the exact unread
  bytes survive the copy. `Following.refines` relates the loop state
  to the next step of the base evaluator.
* [Eval.Payload.secondFits](RV64/EvalPayloadTwo.lean) follows the
  second reader through return when the payload fits the first
  allocation. The [reused buffer](RV64/EvalPayloadReuse.lean) takes
  the new payload. The [stack copy](RV64/EvalPayloadPreserve.lean)
  retains every original byte. The [interpreter frame](RV64/EvalPayloadReadFits.lean)
  survives both a successful read and a malformed token.
* [Eval.Payload.secondGrowth](RV64/EvalPayloadSecondGrowth.lean) checks
  the second insertion through return, with both payloads, the reader
  and the exact script suffix still available.
* [Eval.Payload.secondCopy](RV64/EvalPayloadSecondCopy.lean)
  checks the RV64 call for the second insertion. The stack
  still holds the first payload. The second vector has the
  correct length even when its allocation has room to spare.
* [Eval.Payload.second](RV64/EvalPayloadBoth.lean) covers any
  nonempty suffix after a legal first data push. For a larger second
  payload, the [reader](RV64/EvalPayloadLarger.lean) allocates the
  new length and releases the old buffer. The [live ranges](RV64/EvalPayloadLive.lean)
  protect the [first stack item](RV64/EvalPayloadRetained.lean)
  during both calls. The [return](RV64/EvalPayloadGrow.lean) reaches
  the interpreter's result test with the larger of the two lengths
  as the reader capacity.
* [Eval.Copy.returns_zero](RV64/EvalCopyReturn.lean) checks the
  RV64 interpreter for OP_0 with MINIMALDATA off. [Copy.ready](RV64/EvalCopyReady.lean)
  supplies the empty source from the token read. [Copy.insert](RV64/EvalCopyInsert.lean)
  checks the allocation and [return path](RV64/EvalCopyCall.lean).
  The interpreter succeeds with one empty item on the stack.
  `Success.refines` proves agreement with the base evaluator.
* [Verify.topItem](RV64/VerifyTruth.lean) checks the linked stack
  test after the second interpreter call. It branches according to
  `Script.castToBool` for any represented item shorter than 2³¹ bytes.
  [Verify.runPositive](RV64/VerifyPositive.lean) joins the second
  interpreter call to the true branch for OP_1 through OP_16.
* [X86.Verify.clearProgram](X86/VerifyTemplates.lean) checks the
  aligned vector initialization and the saved witness mask. The
  same module checks each path to the two linked template calls.
* [X86.Verify.afterP2SH](X86/VerifyDecision.lean) checks the final
  decision after the template misses with CLEANSTACK off. When
  witness verification is enabled, a nonempty witness selects the
  unexpected-witness error path.
* [X86.Verify.chooseShort](X86/VerifyBranches.lean) covers all three
  flag paths after a true stack test on a short script. It selects
  success exactly when witness checking is disabled or the witness
  is empty, with CLEANSTACK off and witness implying P2SH.
* [X86.Verify.publish](X86/VerifyPublish.lean) writes zero or 42
  when the caller supplied a status pointer. The verifier bypasses
  the empty program and backup vectors and reaches the destructor
  with the main stack bounds and the result in saved registers.
* [X86.Verify.callWitness and callP2SH](X86/VerifyTemplateCalls.lean)
  follow both linked template calls through their returns. The saved
  script pointer and witness mask survive both helper frames.
* [X86.Verify.shortP2SH and shortWitness](X86/VerifyShapes.lean)
  check both short-script helper returns through RET. Both reject
  lengths zero through three using only the size field.
* [X86.Verify.numberP2SH and numberWitness](X86/VerifyNumberShapes.lean)
  rule out both templates when OP_1 through OP_16 precedes zero to
  201 NOPs. Both helpers inspect the original script at candidate
  lengths, whether the bytes live inside or outside the object.
* [Verify.shortP2SH and Verify.shortWitness](RV64/VerifyShapes.lean)
  check both linked template predicates for scripts of zero through
  three bytes. Both return false from the size alone on either storage
  layout and preserve all memory outside their private frames.
* [Verify.P2SH.returns_matches](RV64/P2SH.lean) proves that Core RV64
  recognizes exactly the scripts accepted by Script.isPayToScriptHash.
  It covers both prevector layouts for every represented length and
  checks the reads, saved registers and 32-byte frame.
* [Verify.Witness.decideHeader and returns_none](RV64/WitnessDecision.lean)
  prove the Core RV64 witness decision for both layouts. When the
  Script parser finds no program, the helper returns false and restores
  its caller. A match reaches the version store with the right value.
* [Verify.Witness.afterNew](RV64/WitnessCopied.lean) follows Core
  RV64 from the allocator return, checks the witness program copy
  and installs all three pointers in an initially unallocated vector.
  The helper returns one and restores the saved registers.
* [Verify.Witness.returns_some](RV64/WitnessProgram.lean) checks the
  successful RV64 IsWitnessProgram call from entry through the return
  with an initially unallocated vector. It publishes the parsed version
  and program under one [operator new contract](RV64/WitnessInputs.lean).
* [Verify.returns_sequenceOverLimit](RV64/VerifyStackExcessSpend.lean)
  preserves status seven through cleanup when the interpreter
  rejects at depth 1,001. The verifier skips the truth scan.
* [Verify.returns_sequence](RV64/VerifySequenceSpend.lean) proves
  the RV64 verdict for an empty scriptSig and a nonempty sequence
  of locking pushes within the size, payload and stack limits.
* [Verify.finishSequence](RV64/VerifySequenceFinish.lean) uses the
  ordered interpreter result to check the top item and complete
  both verdict paths. [SequencePushed.agrees](RV64/VerifySequencePushed.lean)
  identifies the whole stack with the independent evaluation.
* [Verify.MainStack.test](RV64/VerifyStackTest.lean) scans the
  last occupied slot even when the array has spare capacity.
  [MainStack.finish](RV64/VerifyStackReturn.lean) follows
  the selected branch through the status write and all releases.
* [Verify.finishStack](RV64/VerifyStackFinish.lean) releases
  any nonempty list of owned payloads and then the array at its
  original capacity, preserving the caller and the saved verdict.
* [Verify.finishTwo](RV64/VerifyPairFinish.lean) checks two payload
  releases followed by the 48-byte array release and guard check.
  [Both branches](RV64/VerifyPairOutcome.lean) preserve the verdict.
* [Verify.finishOne](RV64/VerifyRelease.lean) checks the cleanup
  of a single element with an empty stack copy. The verifier frees
  any allocated payload before the vector itself, checks its guard
  and returns the verdict in a0 under the sized delete contracts.
  The caller regains its original s5.
* [Verify.afterP2SH](RV64/VerifyWitness.lean) decides whether a
  witness is unexpected after both template checks return false.
  [Verify.publish](RV64/VerifyVerdict.lean) clears the error or
  writes code 42 when the caller supplies an output. It reaches
  the common stack destructor with the corresponding verdict.
  [Verify.returnDecision](RV64/VerifyDecision.lean) carries both
  results through the sized deletes and the checked return.
* [Verify.clearProgram](RV64/VerifyTemplates.lean) checks the flag
  branch and local initialization. `invokeWitness` and `invokeP2SH`
  pass the locking script to the linked helpers. Both routes into
  the P2SH call preserve a zero witness match word.
* [Verify.chooseShort](RV64/VerifyBranches.lean) follows all three
  flag combinations with witness implying P2SH and CLEANSTACK off.
  It executes the [linked calls](RV64/VerifyTemplateCalls.lean)
  and their returns before deciding whether the witness is unexpected.
  [Verify.finishShort](RV64/VerifyShort.lean) composes that decision
  with status handling and cleanup from a true top item to the caller.
* [Verify.reachPk](RV64/VerifyEmpty.lean) starts at the verifier
  entry with an empty unlocking script. It checks the first evaluation
  and reaches the second call with the selected witness, P2SH bit,
  two empty stack headers and all caller saves in place.
  [Locking.program](RV64/VerifyLocking.lean) preserves the coin's
  script and reader. [Suffix.continuation](RV64/VerifySuffix.lean)
  derives the template and cleanup inputs from the original maps,
  flags, witness representation and saved registers.
* [Verify.fromPositivePk](RV64/VerifyFromPk.lean) starts at the
  second RV64 EvalScript entry. For OP_1 through OP_16 and an empty
  unlocking script, the caller gets the selected input's `scriptCheck`
  verdict. The theorem assumes the saved caller state, flag and
  witness representation at that call and the allocation contracts.
* [Verify.returns_positive](RV64/VerifyPositiveSpend.lean) starts at
  the RV64 verifier entry for the same inputs. [Numeric.positive](RV64/VerifyNumeric.lean)
  supplies the interpreter's helper inputs across the prefix. The
  verifier accepts unless witness enforcement finds a nonempty
  witness. It returns the verdict, restores the saved registers
  and preserves protected reads across four fills, two allocations
  and two releases.
* [Verify.returns_positiveNops](RV64/VerifyNopSpend.lean) checks the
  selected verdict through the RV64 verifier return after zero to 201
  OP_NOPs and one OP_1 through OP_16. The original locking script
  survives both allocations. The [template calls](RV64/VerifyNonmatchingCalls.lean)
  return false and the verifier checks for an unexpected witness.
* [Verify.reachPkNops](RV64/VerifyNopUnlock.lean) proves that
  a nonempty scriptSig of up to 201 OP_NOPs reaches the locking
  script with the chosen witness, P2SH flag and both stacks intact.
  [Verify.returns_nopsEmpty](RV64/VerifyNopsEmpty.lean) proves
  that an empty locking script then leaves the selected input
  without a true stack item. The verifier returns false.
* [Verify.returns_bothNops](RV64/VerifyBothNops.lean) allows 1 to
  201 OP_NOPs in scriptSig and 0 to 201 more before OP_1 through
  OP_16 in scriptPubKey. The counts are independent. The verifier
  returns true unless the witness rule rejects an unexpected witness.
  [VerifyReaderInputs](RV64/VerifyReaderInputs.lean) shows why
  the second call can reuse the first token reader's frame.
* [Verify.unlock_numeric](RV64/VerifyNumericUnlock.lean) proves
  that up to 201 OP_NOPs and a positive small integer in scriptSig
  leave the encoded number in the actual main stack. The interpreter
  returns to the P2SH decision with the selected witness and an
  empty copy vector. The locking script still has to execute.
* [Verify.passStack](RV64/VerifyPassStack.lean) checks the path
  from the first successful interpreter return to the second
  call when P2SH is off. Both zero fills preserve all six stack
  pointers, the selected witness and the caller's saved registers.
* [Verify.reachPkNumeric](RV64/VerifyPassNumber.lean) follows
  the numeric unlocking script from verifier entry to the next
  interpreter. Its single item still holds the byte produced by
  the independent evaluator. The stack at the second call
  points to both allocations from the first interpreter.
* [Verify.returns_numericEmpty](RV64/VerifyNumericSpend.lean)
  proves that an empty locking script accepts the number left
  by scriptSig after up to 201 OP_NOPs with P2SH, WITNESS,
  SIGPUSHONLY and CLEANSTACK off. The verifier releases both
  allocations and returns the selected input's Script verdict.
* [Verify.evaluateNops](RV64/VerifyStackNops.lean) checks either
  interpreter call with up to 1,000 inherited items. The reader
  leaves both vector headers and all disjoint reads intact.
* [Verify.returns_numericNops](RV64/VerifyInheritedSpend.lean)
  checks the same numeric input with 1 to 201 OP_NOPs in the
  locking script. The second call counts its operations separately
  and the verifier returns true after both releases.
* [Verify.requestStackCopy](RV64/VerifyCopyRequest.lean) follows
  the P2SH branch to a request for 24 bytes per stack element
  at depths 1 through 1,000. [Verify.reachCopyNumber](RV64/VerifyCopyNumber.lean)
  reaches that request from VerifyScript entry with the numeric
  input's original vector and payload intact.
* [Verify.startCopyPayload](RV64/VerifyCopyStart.lean) checks the
  next allocation request for a first element of 1 to 520 bytes.
  [Verify.reachCopyPayload](RV64/VerifyCopyPair.lean) reaches that
  call from the numeric input with its original byte intact and
  three cleared pointers in the new header.
* [Verify.saveNumber](RV64/VerifyCopyNumberSaved.lean) checks
  the next allocation and the inline one-byte copy. The original
  stack and saved stack each hold the same positive number when
  the verifier reaches the locking script setup.
* [Verify.returnSavedNumber](RV64/VerifySavedReturn.lean) checks
  both interpreter returns with P2SH enabled. One through 201
  locking OP_NOPs preserve both numbers, the selected witness,
  the P2SH bit and the caller's register saves.
* [Verify.decideSavedNumber](RV64/VerifySavedDecision.lean) follows
  the true stack test through the P2SH and optional witness checks.
  The status branch agrees with [scriptCheck](Spend/SavedNops.lean)
  for the selected input. Both stacks remain live at the branch.
* [Verify.publishSaved](RV64/VerifyVerdict.lean) checks the status
  write and computes the saved vector capacity.
  [Verify.releaseSaved](RV64/VerifySavedRelease.lean) checks both
  sized delete requests and the return to the main stack destructor.
* [Verify.returns_savedEmpty](RV64/VerifySavedEmpty.lean) allows
  an empty locking script after a positive numeric push with P2SH
  enabled. [VerifySavedWitness.savedRun](RV64/VerifySavedWitness.lean)
  supplies the caller and runtime for the same OP_1 spend as x86-64.
* [Verify.returns_savedNops](RV64/VerifySavedSpend.lean) proves
  the RV64 return from entry for a positive numeric input followed
  by a locking script of OP_NOPs with P2SH enabled. Core returns
  the selected input's verdict and restores the caller after all
  four calls to sized delete.
* [Eval.handlerAt](RV64/EvalFirstHandler.lean) checks dispatch
  from a decoded one-byte token at any active position with the
  mask and empty work vectors intact, excluding OP_CODESEPARATOR.
  [Verify.returns_opcodeFailure](RV64/VerifyOpcodeFailure.lean)
  uses this result for 140 failing opcode values following up to
  201 OP_NOPs in either script. It checks which status takes
  priority and proves agreement with the selected input's verdict.
* [Eval.readerAfterNops](RV64/EvalNopCursor.lean) reaches the
  reader with the original remaining bytes and mask after up to
  201 OP_NOPs. [Verify.returns_malformedNops](RV64/VerifyMalformedNops.lean)
  checks both script positions through the return to the caller
  when the next token is truncated.
* [Verify.returns_direct](RV64/VerifyDirect.lean) checks the
  [first nonempty script](RV64/VerifyFirst.lean) at either base
  interpreter call. An initial OP_RETURN or base OP_CHECKSIGADD
  within the script size limit rejects the input. The
  [linked handlers](RV64/EvalDirectError.lean) report 3 or 15.
* [Verify.returns_badUnlock](RV64/VerifyBadUnlock.lean) checks a
  nonempty unlocking script with an initial [Script failure](Spend/BadUnlock.lean).
  With SIGPUSHONLY off and at most 10,000 bytes, a malformed first
  push, a disabled or invalid opcode, either VERIF byte or one of
  48 operations requiring a stack item rejects the selected input.
  [The first interpreter return](RV64/VerifyFailedSig.lean) skips the
  locking script and preserves the error code through cleanup.
* [Verify.returns_underflow](RV64/VerifyStackSpend.lean) proves that
  an empty unlocking script and any of these 48 initial operations
  reject the selected input, in agreement with [scriptCheck](Spend/Underflow.lean).
  SIGPUSHONLY is off and the locking script fits within 10,000 bytes.
* [Verify.returns_invalid](RV64/VerifyInvalidSpend.lean) proves that
  an invalid or VERIF first byte rejects the selected input on RV64,
  in agreement with [scriptCheck](Spend/Invalid.lean). The unlocking
  script is empty, SIGPUSHONLY is off and the locking script fits
  within 10,000 bytes.
* [Verify.returns_disabled](RV64/VerifyDisabledSpend.lean) proves
  rejection on RV64 when the unlocking script is empty and the
  locking script starts with any disabled opcode. With SIGPUSHONLY
  off, every suffix within the script size limit gives the selected
  input's [scriptCheck](Spend/Disabled.lean) verdict.
* [Verify.returns_malformed](RV64/VerifyMalformedSpend.lean) checks
  the RV64 rejection of an empty unlocking script and any locking
  script of at most 10,000 bytes whose first token is truncated.
  With SIGPUSHONLY off, it returns false with optional status 15
  and agrees with [scriptCheck](Spend/Malformed.lean) for every witness.
* [Verify.returns_overCount](RV64/VerifyCountSpend.lean) checks the
  RV64 return after 201 OP_NOPs and another counted opcode. With an
  empty unlocking script and SIGPUSHONLY off, the verifier returns
  false, retains status 6 if requested and agrees with the selected
  input's [scriptCheck](Spend/OverCount.lean) for any remaining bytes
  within the script size limit.
* [Verify.returns_oversize](RV64/VerifyOversizeSpend.lean) proves
  rejection for an empty scriptSig and a complete first push over
  520 bytes in a locking script of up to 10,000 bytes. The
  [linked size test](RV64/EvalOversize.lean) precedes dispatch.
  [Cleanup](RV64/EvalDiscard.lean) frees the reader buffer and
  [preserves the verifier frame](RV64/VerifyDiscardFrame.lean).
  The verdict agrees with [scriptCheck](Spend/Oversize.lean)
  for any remaining bytes, including a malformed suffix.
* [Verify.pairTest](RV64/VerifyPairStart.lean) follows the second call
  to EvalScript through its return and scans the second stack entry.
* [Verify.returns_pair](RV64/VerifyPairSpend.lean) proves the RV64
  verdict for two complete nonempty locking pushes and an empty
  scriptSig. It checks both payload releases and the array release.
* [Verify.returns_payload](RV64/VerifyPushSpend.lean) checks the
  RV64 verdict for an empty scriptSig and one nonempty push of
  1 to 520 bytes. The [entry facts](RV64/VerifyPushEntry.lean)
  supply the actual reader and copy inputs. The [truth scan](RV64/VerifyPushTest.lean)
  recognizes negative zero. Both [return paths](RV64/VerifyPushReturn.lean)
  release the payload and its header. The verdict agrees with
  [scriptCheck](Spend/Payload.lean), including an unexpected witness.
* [Verify.returns_zero](RV64/VerifyZeroSpend.lean) proves the RV64
  verifier rejects an empty scriptSig and OP_0 with SIGPUSHONLY
  and MINIMALDATA off. [Zero.inputs](RV64/VerifyZeroEntry.lean)
  establishes the copy inputs. [Zero.cleanup](RV64/VerifyZeroFrame.lean)
  preserves the caller saves and guard. [Verify.returnFalse](RV64/VerifyFalse.lean)
  checks the optional error, single sized release and actual return.
  The verdict agrees with `scriptCheck` for every witness.
  [returns_zeroNops](RV64/VerifyZeroNops.lean) follows the
  interpreter through one to 201 trailing OP_NOPs before the
  verifier checks the same empty item.
  [returns_numberSuffix](RV64/VerifyNumberSuffix.lean) checks the
  one-byte numeric item after zero through 201 OP_NOPs, including
  both template calls and the unexpected witness decision.
  [returns_zeroOverLimit](RV64/VerifyZeroOverLimit.lean) checks
  that the 202nd OP_NOP after OP_0 fails before the truth check.
  The verifier releases the copied item and returns false.
  [returns_numberOverLimit](RV64/VerifyNumberOverLimit.lean)
  covers OP_1 through OP_16 with the same 202 OP_NOPs. Both
  the payload and the stack element are released.

Why it matters: EvalScript succeeds on an empty program. VerifyScript
rejects the spend when the stack is still empty after both calls.
The [finite replay](../../../Verification/ISA/CoreSpendCheck.lean) checks
this distinction on both architectures. A positive constant gives
both verifiers a true stack item. The selected input's witness can
still change their final verdict.

## Core Script helpers

The [token reader contracts](Core/README.md) specify how far
GetScriptOp advances on success and on malformed input. They also
show which script bytes and caller fields survive each store when
GetSigOpCount requests just the opcode. On both architectures
`GetOp.returns_getScriptOp` proves the result, the guard check and
the return to the original caller in the successful-access model.
Both `SigOps.returns_getSigOpCount` theorems use that reader to prove
the exact signature opcode count under the documented size bound.

[GetOp.checked_getScriptOp](RV64/GetOpNull.lean) checks the entire
RV64 call with null data output for every represented script suffix.
The proof covers exhaustion, malformed length fields, short payloads
and all successful reads. It needs no allocator response.
[SigOps.checked_getSigOpCount](RV64/SigOps.lean) uses that result
for every iteration of the counter and checks both frames under
one permission map. It returns the exact natural count when 20 times
the script length is below 2³¹.

[X86.GetOp.checked_getScriptOp](X86/GetOpNull.lean) checks every
represented suffix with a null output vector on x86-64. The linked
reader handles unaligned length fields, exhaustion, truncation and
all successful reads. It returns through RET with the original
saved registers and uses no external calls.

[X86.SigOps.checked_getSigOpCount](X86/SigOps.lean) checks the
counter and its nested reader calls under the same permission map.
It returns the exact Lean count for either accuracy flag when
20 times the script length is below 2³¹. The word theorem covers
the 32-bit result without this arithmetic bound.

[X86.GetOp.checked_withRoom](X86/GetOpVector.lean) checks a
non-null vector with room for the result. The reader clears the
vector, parses the suffix, copies the payload into existing storage
and sets the finish pointer. A failed read leaves the vector empty.

[X86.GetOp.checked_vector](X86/GetOpCheckedResult.lean) also handles
growth. The reader requests exactly the payload length, copies the
data, releases a non-null old buffer and returns with the allocated
pointer in the vector. The two linked calls have explicit runtime
contracts.

[GetOp.returns_one](RV64/GetOpChecked.lean) also checks instruction
and data permissions from entry through return on Core RV64 for OP_0
and all opcodes above OP_PUSHDATA4. The caller can omit the vector
or supply one with three null pointers. The
[entry](RV64/GetOpEntry.lean) checks all ten saves and the
[reader body](RV64/GetOpOne.lean) checks the one-byte cursor advance,
optional vector reads and opcode store.

[X86.GetOp.returns_one](X86/GetOpChecked.lean) proves the same
one-byte results on x86-64. The [reader body](X86/GetOpOne.lean)
handles both vector choices. The [shared epilogue](X86/GetOp.lean)
checks the thread canary, six saved registers and RET with the
caller's permission map.

When the caller also requests the pushed bytes, `GetOp.returns_vector`
proves the iterator, opcode, result and vector contents from entry
through return. If the old capacity is too small, this uses explicit
contracts for operator new and sized delete. When the bytes fit,
`GetOp.returns_withRoom` proves the result without either contract.

[RV64.GetOp.checked_vector](RV64/GetOpCheckedResult.lean) checks
instruction and data permissions through return on both branches.
The trace uses only checked steps for a fitting payload. On growth
the new header names the exact allocation from the reached call.

## Single-key and multisig spend rules

These rules belong to the independent Script side. Each one reduces
`scriptCheck` for a selected input to one signature or multisig answer, so
a proof about a binary's CHECKSIG helper can serve every single-key
template. No binary is involved yet. The matching helper result for an
arbitrary script code is still open.

Checked claims:

* [DataPushes](Spend/DataPushes.lean) covers unlocking scripts of data
  pushes with 0 to 520 bytes each and keeps the original push opcodes.
* [KeyScript.answers and keyHash_answers](Spend/ScriptAnswer.lean) run
  the P2PK and P2PKH scripts for base and witness v0 with other items
  below the operands.
* [verifyScript_answer, verifyScript_scriptHashAnswer,
  verifyScript_nativeProgram and
  verifyScript_nestedProgram](Spend/AnswerVerdict.lean) keep the exact
  error of each place a script can appear.
* [scriptCheck_pubKey, scriptCheck_keyHashAnswer and their P2SH
  forms](Spend/LegacyRules.lean) decide legacy spends. The key may have
  any length from 0 to 520 bytes.
* [scriptCheck_witnessKeyHash, scriptCheck_witnessPubKey and
  scriptCheck_witnessScriptKeyHash](Spend/WitnessRules.lean) decide
  P2WPKH and single-key P2WSH. The nested theorems add the redeem
  script's hash and its canonical push.
* [scriptCheck_keyPath and scriptCheck_tapscriptPubKey](Spend/TaprootRules.lean)
  decide the P2TR key path and the tapscript leaf `<key> OP_CHECKSIG`,
  with or without an annex. These end in a Schnorr check rather than
  `checkSigAnswer`.
* [passes_multisigAnswer_iff and
  checkMultiSig_answer](Spend/MultisigAnswer.lean) state one
  CHECKMULTISIG for any script code. It passes exactly if the signatures
  verify in order against some of the keys, with DERSIG and NULLDUMMY.
* [MultisigScript.answers](Spend/MultisigScript.lean) runs the m-of-n
  script with 0 to 20 keys and either spelling of the counts.
* [scriptCheck_multisigAnswer, scriptCheck_scriptHashMultisig,
  scriptCheck_witnessMultisig and
  scriptCheck_nestedMultisig](Spend/MultisigRules.lean) decide bare, P2SH
  and P2WSH multisig. The number of supplied signatures must match the
  script.
* The fixtures sign [the ten ECDSA
  forms](../../../Tests/SingleKeyRules.lean), [both Taproot
  paths](../../../Tests/TaprootRules.lean) and [the four multisig
  forms](../../../Tests/MultisigRules.lean). They check that the
  hypotheses hold for honest and damaged spends.

The rules assume the operand counts of an ordinary spend. A P2PK input
with no push, or a P2WSH input with the script alone, needs its own rule.

Why it matters: the four binaries agree with Script on P2PKH only because
that verdict has a closed form. These forms give the later spend types the
same target.

## btcd tapscript opcodes on RV64

These theorems follow btcd's linked RV64 code for the opcodes that check
signatures in a tapscript. The stack, the budget and all addresses are
arbitrary. They join the functions with the
[contract of the script loop](RV64/LoopObligations.lean).

Checked claims:

* [checkSig_leaf](RV64/CheckSigTapscript.lean) runs opcodeCheckSig from its
  entry through both pops and the BIP342 check to the push. For every stack
  the result is that of the Script rule for OP_CHECKSIG. An answer lowers the
  signature budget by 50 unless the signature is empty.
* [checkSigAdd_leaf](RV64/SigAddTapscript.lean) does the same for
  OP_CHECKSIGADD, with its three pops and the push of the count.
* [multisig_disabled](RV64/MultisigTapscript.lean) shows that the function of
  OP_CHECKMULTISIG returns an error in a tapscript.
* [OpcodeNeeds.tapscript](RV64/TapscriptRuns.lean) collects the proofs of all
  opcodes for one tapscript, with the VERIFY forms.
  [TapscriptNeeds](RV64/TapscriptNeeds.lean) lists the premises beyond those
  of older scripts: the leaf hash, the annex and the spent outputs in memory,
  the services of the signature check, and enough stack and heap.

* [sample_premises](RV64/LeafModelExample.lean) gives one concrete spend that
  meets all these premises together, with the linked code, one memory and one
  library. The witness has an annex. `sample_runs` shows that btcd's loop runs
  its leaf script `<key> OP_CHECKSIG OP_NOT` to the end and leaves `1` on the
  stack.
* [leaf_runs](RV64/LeafModelRun.lean) states the same agreement with the Script
  rule for every leaf script of at most 10,000 bytes in this memory, for any
  transaction in range and any witness, with an annex and without one.

SHA-256, the curve functions and the Go runtime are contracts. The example
starts at the first opcode of the leaf script, so it says nothing about the
check of the commitment.

Why it matters: P2TR script path spends run these opcodes. The script loop
needs one proof for each opcode, and these were the last ones for tapscript.

## Write-barrier reservations on both fork builds

The two Go builds share a [buffer layout](Barrier.lean). The
goroutine points to its machine, which points to the processor.
Two words there give the next free address and the exclusive limit.

Checked claims:

* `Buffer.saved` preserves the two pointers and both fields when
  the helper saves registers in a separate frame.
* [RV64](RV64/Reserve.lean) and [x86-64](X86/Reserve.lean) prove
  `Barrier.enterTwo` and `Barrier.enterThree` for the linked stubs.
  They request 16 and 24 bytes, respectively. `Barrier.capacity`
  reaches the comparison with the actual bounds from memory.
  `Barrier.reserve` returns the old cursor in x24 or R11 and
  replaces the cursor in memory with the sum if the request fits.
  The only other writes are the stack saves.
* [RV64](RV64/Flush.lean) and [x86-64](X86/Flush.lean) prove
  `Barrier.flush`. An oversized request whose sum does not wrap
  reaches the address of the linked flush wrapper with the exact
  caller saves and continuation.
* [Spill](Spill.lean) proves that a consecutive sequence of word
  stores preserves disjoint memory and gives the expected value at
  each slot. [RV64](RV64/Reload.lean) and [x86-64](X86/Reload.lean)
  use this in `Barrier.reload` to recover all slow-path saves from
  the frame after the flush.
* [RV64](RV64/Retry.lean) and [x86-64](X86/Retry.lean) prove
  `Barrier.recheck` and `Barrier.retry`. From the continuation after
  a flush, the helper rereads the buffer pointers and returns the
  current cursor if the original request now fits. `Barrier.finish`
  is the common proof from the capacity test to the retired return.
* [Refill](Refill.lean) describes the cursor reset and proves
  `selected_range`. With a valid starting cursor and sufficient
  total capacity the chosen interval fits in the original buffer.
* [RV64](RV64/FlushFrame.lean) and [x86-64](X86/FlushFrame.lean)
  prove `pendingFrame` and `pendingSlots`. The pre-call stores stay
  inside the stack reservation. Preserving its live words suffices
  for the register reloads and the eventual return to the caller.
* [RV64](RV64/Flushed.lean) and [x86-64](X86/Flushed.lean) prove
  `Barrier.afterFlush` with one external step at the mapped flush
  wrapper. [RV64](RV64/BarrierResult.lean) and
  [x86-64](X86/BarrierResult.lean) prove `Barrier.returns` from
  either stub through the return, for both capacity outcomes.
  The old cursor is returned if the request fits. Otherwise the
  result is the start of the buffer. The cursor advances by 16
  or 24 bytes from that address.
* [BarrierFrame](BarrierFrame.lean) separates the caller's protected
  memory from the helper's stack, cursor and granted slots.
  `Area.fill` and `Recorded.framed` prove what the caller writes and
  what it can still read after updating the receiver. The
  [RV64](RV64/BarrierSite.lean) and [x86-64](X86/BarrierSite.lean)
  proofs of `Site.run` apply the reservation theorem at the actual
  call state and bound the returned interval.

Why it matters: The Go tokenizer records pointers in this buffer
when the collector enables the write barrier. The fast path uses no
external response. The slow path uses the
[flush contract](../../../Verification/ISA/README.md#flush-contract).
Both width-one branches use these results.

The [two-word sites](PointerUpdate.lean) cover the opcode and data
stores of direct and prefixed pushes plus the three error exits.
On [RV64](RV64/Pair.lean) and [x86-64](X86/Pair.lean), `Pair.call`
and `Pair.fill` check the links and stores. Both [RV64](RV64/LogPair.lean)
and [x86-64](X86/LogPair.lean) prove `Pair.log` from the load of the old
field to the receiver store. Each pair contains the new pointer followed
by the old one. The x86-64 prefixed opcode case reloads the saved record
from the caller stack after the reservation.

## Next on both fork builds

The linked tokenizer checks the error interface before it compares the
signed 32-bit cursor and slice length. Only a live cursor increments
the ordinal and reads the next script byte.

Checked claims:

* The [RV64](RV64/Next.lean) and [x86-64](X86/Next.lean) entry proofs
  `returns_false_of_stopped` give a finite false return on a prior error
  or exhaustion. The saved register is the only write. On a live call
  `returns_of_lookup` and `advanced_ordinal` account for the increment.
* [after_advance](Lookup.lean) preserves the represented script and
  table reads across the stack spill and ordinal increment, given the
  stated disjointness conditions.
* [RV64](RV64/Lookup.lean) and [x86-64](X86/Lookup.lean) each prove
  `lookup_selects_width` from the mapped bytes. The linked branch selects
  the one-byte path exactly when the Lean width is one. On a represented
  live cursor, `returns_of_width` reduces the whole call to a proof at
  the selected branch.
* [one_result](OneByte.lean) connects the published fields to `Token.read`.
  With the barrier disabled, [RV64](RV64/OneByte.lean) and
  [x86-64](X86/OneByte.lean) prove `returns_one_of_barrier_disabled`.
  From entry, the function publishes a width-one token with a nil data
  slice, advances the cursor and ordinal and returns 1 to the caller.
* With the barrier enabled, [RV64](RV64/EnabledOne.lean) and
  [x86-64](X86/EnabledOne.lean) prove `returns_one_of_barrier_enabled`.
  The two paths share `arrives_one` through the flag test and
  `finishOne` for the final stores and return. In between, `callThree`
  and `fillThree` check the call and stores on [RV64](RV64/Three.lean)
  and [x86-64](X86/Three.lean). Both [RV64](RV64/LogThree.lean)
  and [x86-64](X86/LogThree.lean) prove that the new record,
  previous record and previous data pointer survive in the buffer.
  [ProtectedInput.one](ProtectedInput.lean) proves the cursor, ordinal,
  backing script and tables still represent the width-one result.
* [read_direct](Direct.lean) gives the exact length check for direct
  pushes. [RV64](RV64/Direct.lean) and [x86-64](X86/Direct.lean)
  prove `direct_bounds` from the width branch. A truncated push takes
  the error path. An exact fit takes the same path as a shorter push.
* [push_result](Push.lean) checks the new slice against `Token.read`,
  including every byte reachable through the published data pointer
  up to its length. Both [RV64](RV64/Push.lean) and [x86-64](X86/Push.lean)
  prove `returns_direct` from entry with sufficient stack and the Go
  barrier disabled. The return covers every complete OP_DATA_1 through
  OP_DATA_75 at any represented cursor.
* [read_prefixed](Prefix.lean) relates the little-endian field in memory
  to the independent parser. For PUSHDATA1, PUSHDATA2 and PUSHDATA4,
  [RV64](RV64/Prefix.lean) and [x86-64](X86/Prefix.lean) prove
  `prefix_bounds`. A truncated field reaches the header error branch.
* [RV64](RV64/Field.lean) and [x86-64](X86/Field.lean) prove
  `load_length` for all three widths, including the [base pointer](Field.lean)
  when the remaining capacity is zero. Given the decoded length and
  available bytes, `payload_bounds` takes the publication branch exactly
  when the payload fits. A set sign bit always takes the error branch.
* [RV64](RV64/Payload.lean) and [x86-64](X86/Payload.lean) each prove
  `returns_prefixed` from entry through return for every complete
  PUSHDATA1, PUSHDATA2 and PUSHDATA4 with sufficient stack and the
  barrier disabled. [slice_result](Push.lean) checks the exact pointer,
  length, capacity and contents of the returned slice. On an empty push
  ending at the capacity limit the pointer stays at the length field.
* [RV64](RV64/EnabledPush.lean) and [x86-64](X86/EnabledPush.lean)
  prove `enabledDirect` and `enabledPrefix` from the cursor update
  through the return. Each uses two linked write barriers. The second
  starts at the cursor left by the first. Both preserve the protected
  caller bytes outside the published fields, including across a flush.
* [success_cases](Success.lean) partitions all successful reads by their
  opcode. [RV64](RV64/Success.lean) and [x86-64](X86/Success.lean)
  prove `returns_of_read` for any such token with sufficient stack and a
  disabled barrier. The caller gets the token's exact data, a tokenizer
  for the unread suffix and preservation of every read disjoint from the
  receiver and the named stack slots.
* [failed_read](PushFailure.lean) classifies every parser failure.
  [RV64](RV64/Malformed.lean) and [x86-64](X86/Malformed.lean) prove
  `error_of_failed_at`, reaching the corresponding error block from
  entry. They use `arrives_of_lookup` to stop before a runtime call.
* [RV64](RV64/Concat.lean) and [x86-64](X86/Concat.lean) each prove
  `concat_of_failed_read`. When the parser rejects a push at a live
  cursor, the machine reaches `runtime.concatstring4` with the exact
  argument words and return address. This holds for either value of
  the write barrier flag. On RV64 the trace crosses the linker trampoline.
* [Names](Names.lean) checks the pointers and lengths in all 256
  records on each target. `names_rv64` and `names_amd64` bound each
  name to 4–22 bytes in the read-only load segment. In
  [StringArgs](StringArgs.lean), both `ConcatArgs.input` theorems show
  that the four string reads stay within a readable segment and their
  lengths sum to 59–79 bytes.
* [RV64](RV64/Box.lean) and [x86-64](X86/Box.lean) prove `enter_box`
  starting at each string helper return site. The type argument to
  `runtime.convT` matches the second word of the pinned error interface
  table. The [stack value](ErrorValue.lean) holds error code 27 and
  the two string words. The three stores preserve disjoint reads.
* [RV64](RV64/Publish.lean) and [x86-64](X86/Publish.lean) prove
  `returns_error` from each `runtime.convT` return site with the barrier
  disabled. The machine installs the table and object pointers, restores
  the caller's frame and returns false. The table pointer is nonzero.
* [WithCalls](WithCalls.lean) composes native steps and an explicit
  external relation. `Through.expand` replaces each external edge with
  its implementation trace if supplied. `run_closed` on each target
  recovers the original return predicate when there are no external edges.
* [RuntimeData](RuntimeData.lean), [PackedError](PackedError.lean) and
  [Footprint](Footprint.lean) track the protected bytes through the two
  calls. [Rejected](Rejected.lean) shows that publishing the interface
  preserves the error and its description. The next call sees the error.
* [RV64](RV64/ErrorRuntime.lean) and [x86-64](X86/ErrorRuntime.lean)
  define the [helper contracts](../../../Verification/ISA/README.md#go-error-contracts).
  Each `box_of_concat` composes the two calls and the instructions between
  them. The runtime supplies the string and its boxed error copy.
* [RV64](RV64/Failure.lean) and [x86-64](X86/Failure.lean) prove
  `returns_of_failed_read` at Next entry. For any failed read at a live
  cursor with sufficient stack, stable disabled barrier and the two
  helper contracts, Next increments the ordinal, preserves the cursor,
  opcode pointer and payload slice header, sets the error and returns
  false. `Footprint.Preserves.byte` preserves the underlying script bytes
  when `Span protect` covers them and `Footprint.Away` separates them from
  the spill, locals and receiver.
* `box_of_failed_read` factors out the common path through the two
  allocations. The [RV64](RV64/EnabledError.lean) and
  [x86-64](X86/EnabledError.lean) continuations prove
  `returns_error_enabled` across the possible flush. From the entry,
  [RV64](RV64/EnabledFailure.lean) and [x86-64](X86/EnabledFailure.lean)
  prove `returns_of_failed_read_enabled`. The flag is stable and
  nonzero. [LiveError](LiveError.lean) proves that protecting the new
  box and string across the barrier preserves the exact error message.
  `Through.weaken` and `WithCalls.weaken` combine the two allocations
  and the conditional flush in one trace.
* Both `returns_next` theorems combine exhaustion, failure and success.
  [Outcome.result](Outcome.lean) gives one for a successful read of
  the suffix and zero otherwise. `Outcome.report` supplies the scanner's
  low byte and opcode and lets it resume at the new cursor, given its
  memory invariant. A prior error uses `returns_false_of_stopped`.
* With a stable enabled flag, [RV64](RV64/EnabledResult.lean) and
  [x86-64](X86/EnabledResult.lean) prove `returns_next_enabled` from
  entry through return on the same inputs. [LiveCursor](LiveCursor.lean)
  retains the script's original capacity and the live tables.
  [LiveOutcome](LiveOutcome.lean) gives the full result word and
  the exact remaining suffix on success. The successful paths require
  the reservation contracts only for the selected width.

Why it matters: The same prefix serves all 256 opcodes. The machine checks
distinguish a truncated length field from a short payload. The runtime can
affect allocation and the error bytes. The linked caller decides failure.
Successful pushes still need both enabled pointer updates in sequence.

## ScriptHasOpSuccess on both fork builds

The scanner asks Next for one token at a time. A failed read stops the
scan. On success it looks up the opcode and either returns immediately
or continues with the bytes after the entire token.

Checked claims:

* [Scan.induction_on_tokens](Scan.lean) derives the result for arbitrary
  scripts by induction on the length of the unread suffix. This skips
  pushed data and stops at a malformed push.
* [mapped_store](Frame.lean) preserves the mapped code across writes to
  a disjoint stack frame.
* [Fresh.input](Initial.lean) builds the first tokenizer input from
  the initialized fields and the backing script. `Framed.mapped` and
  `Framed.tables` preserve code and opcode metadata outside the frame.
* [RV64](RV64/Scan.lean) and [x86-64](X86/Scan.lean) each prove
  `loop_of_next` from a contract on the linked callee. Each call must
  return to the correct address, preserve the caller's saved words and
  tables and report the result of reading exactly one token.
  `loop_with_calls` and `run_of_next` allow the callee to invoke helpers
  under the same external relation throughout the run. Closing that
  relation recovers the original instruction-only scanner theorems.
* [RV64](RV64/ScanEntry.lean) and [x86-64](X86/ScanEntry.lean) each prove
  `fresh`, `framed`, `saved_caller` and `initial_input`. Starting with
  the original slice and live tables in disjoint memory and the barrier
  disabled, the initialization stores represent that slice at cursor
  zero with ordinal minus one. The same modules prove
  `returns_of_next` from entry with sufficient stack. Given that the
  initialized tokenizer represents the input and Next meets its contract,
  the scanner returns 1 iff `OpSuccessScan.scan` returns `.found`.
* [Scan.returns_checked](RV64/ScanChecked.lean) proves the RV64
  result with per-step permissions for both a hit and exhaustion
  with the barrier disabled. The scanner can stop at OP_SUCCESS
  even when the remaining bytes contain an incomplete push. It
  checks all nested reads and restores the caller on both exits.
* [Scan.returns_malformed](RV64/ScanRejected.lean) checks the
  failure path through both error helpers. The scanner returns
  false. The [parser](RV64/ParseRejected.lean) returns the error.
  Each theorem binds the failure index to the live tokenizer.
  The [Sail check](../../../Verification/ISA/SailScanError.lean)
  covers the reached error calls and returns, leaving the two
  external Go responses explicit.
* On x86-64, [Scan.returns_checked](X86/ScanChecked.lean)
  checks reads and writes through early success or exhaustion.
  [Scan.returns_malformed](X86/ScanRejected.lean) and
  [Parse.returns_malformed_at](X86/ParseRejected.lean) identify the
  failing cursor in the live receiver. Both check the stack slots
  through the two Go error calls with the write barrier disabled.
* [ScanMemory](ScanMemory.lean) proves that protected reads outside the
  combined frame survive initialization, a pushed return address and
  each call. `Outside.records` recovers the 256 linked opcode records.
* [RV64](RV64/ScanResult.lean) and [x86-64](X86/ScanResult.lean) prove
  `next_returns` using `returns_next` at each cursor. With sufficient
  stack, a disabled barrier, the stated layout and contracts for
  `runtime.concatstring4` and `runtime.convT`, `returns_scan` proves
  the result from entry to return. It also proves that the script bytes
  and protected reads outside the combined frame survive.
* The same modules prove `returns_scan_enabled` with a stable nonzero
  flag and the reservation and flush contracts. [Fresh.enabled](LiveStart.lean)
  starts the loop. [Chain.transport](CursorBounds.lean) identifies the
  same processor after each call. `returns_next_enabled_cursor` proves
  that a successful read leaves its cursor within the buffer, including
  a cursor exactly at the end. The next call can therefore request
  another reservation without assuming a reset between tokens.

Why it matters: The loop checks both early exits and the back edge in
the linked bytes. A pushed OP_SUCCESS byte is skipped and an OP_SUCCESS
opcode ends the scan even if the following push would be malformed.

## Core CHECKSIG for any script code on x86-64

EvalChecksig is Core's helper for the signature opcodes. The theorems
below follow the linked code from entry to return. The script code, the
transaction, the signature and the key are arbitrary within the stated
bounds, and so are the addresses.

* [X86.CheckSig.checkSig](X86/CheckSigLinkedHelper.lean)
  joins the helper with the linked checker, the digest function and the
  key verifier. The status word, the result byte and the return value
  give the reference answer for BASE and WITNESS_V0.
* [X86.CheckSig.evalChecksig](X86/CheckSigHelper.lean)
  is the same result for any checker that meets a stated condition.
* [X86.CheckSig.pushSignature](X86/CheckSigPush.lean) and
  [X86.CheckSig.deletePattern](X86/CheckSigDelete.lean)
  build the serialized signature and remove it from the script code.
* [X86.Eval.LegacyAny.legacyHash](X86/LegacyHashJoin.lean)
  proves the legacy SignatureHash for every hash type. The script code
  may hold separators and may stop in the middle of a push.
* [X86.CheckSig.legacyDigest](X86/CheckSigLegacyDigest.lean) and
  [X86.CheckSig.witnessDigest](X86/CheckSigWitnessDigest.lean)
  give the checker its two kinds of digest.
* [X86.CheckSig.verifyCall](X86/CheckSigVerify.lean)
  follows CPubKey::Verify with its lax DER parser.
* [Heap](Heap.lean) and [X86.heapLibrary](X86/HeapLibrary.lean)
  state what the storage functions do.
  [X86.CheckSig.slotLibrary_covers](X86/CheckSigLibrary.lean) shows that
  one library meets this contract, the SHA-256 contract and the
  libsecp256k1 contract together.

The storage functions, the SHA-256 services and libsecp256k1 are
contracts. The caller supplies 64 KiB of stack and enough remaining
storage requests. A request is at most 32 KiB, which bounds the script
code. A signature has at most 520 bytes. The index must name an input.
A transaction has at most 2^15 inputs and 2^17 outputs.

## Core P2SH spends on x86-64

VerifyScript runs the unlocking script, the locking script and the redeem
script. The theorems below follow the linked code of EvalScript and of
VerifyScript from entry to return, at any stack and heap address.

* [X86.ScriptHash.agree_legacy](X86/LegacyAgree.lean) covers every legacy
  spend: any unlocking script, any locking script and, for P2SH, any redeem
  script, with any opcodes. The P2SH and witness flags may be on or off. RAX
  is one exactly if `scriptCheck` accepts, and the status word is the code of
  the reference error. [LegacySpend](Spend/LegacySpend.lean) lists what it
  excludes: witness programs while the witness flag is on, the witness flag
  without the P2SH flag, and scripts that read an invalid number, because
  Core reports that with a C++ exception.
* [X86.Interpreter.everyRuns](X86/InterpreterEvery.lean) collects the proofs
  of all 256 opcodes. [runnable_all](X86/InterpreterRunnable.lean) turns it
  into a run of EvalScript for any script.
* [X86.ScriptHash.verifyLegacy](X86/BareVerify.lean) and `verifyBare` in the
  same module are the forms against `verifyScript`. The code that only bare
  scripts reach is in [BareCode](X86/BareCode.lean) and
  [BareEnd](X86/BareEnd.lean).
* [X86.ScriptHash.Loaded.served_legacy](X86/LegacyLoaded.lean) starts the
  call in one concrete memory. The allocator must have room for the requests
  that `legacyRequests` counts.
* [X86.ScriptHash.agree_scriptHashPubKey](X86/ScriptHashAgree.lean) and
  `agree_scriptHashKeyHash` in the same module cover P2SH around P2PK and
  around P2PKH. RAX is one exactly if `scriptCheck` accepts. The status
  word is the code of the reference error. The signature, the key and the
  script hash are arbitrary.
* [X86.ScriptHash.verifyScriptHash](X86/ScriptHashVerify.lean) is the
  general P2SH form. The unlocking script and the redeem script are any
  scripts that EvalScript can run with a known number of storage requests.
* [X86.Interpreter.evalScript](X86/InterpreterEval.lean) proves EvalScript
  for BASE and WITNESS_V0. [SimpleScript](Spend/SimpleScript.lean) allows
  data pushes, OP_DUP, OP_HASH160, OP_EQUAL, OP_EQUALVERIFY and
  OP_CHECKSIG. The script may end in a truncated push.
* [X86.Interpreter.spendRuns](X86/InterpreterSpendOpcodes.lean) proves the
  handlers of the opcodes that hash data or check the transaction:
  OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256, OP_CHECKSIG,
  OP_CHECKSIGVERIFY, OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY. The
  stack is arbitrary and the script may continue with any opcode. SHA-256,
  SHA-1, RIPEMD-160 and the curve functions are contracts. Core's functions
  [CheckLockTime](X86/InterpreterLockTimeCode.lean) and
  [CheckSequence](X86/InterpreterSequenceCode.lean) are proved.
* [X86.Interpreter.arithmeticRuns](X86/InterpreterArithmetic.lean) proves the
  handlers of the opcodes that push or compute with numbers: OP_1NEGATE,
  OP_1 to OP_16, OP_DEPTH, OP_SIZE, the six unary and the thirteen binary
  arithmetic opcodes, and OP_WITHIN. The stack is arbitrary and the script
  may continue with any opcode. A number operand of more than four bytes is
  excluded, because Core reports it with a C++ exception.
* [X86.Interpreter.loopRuns](X86/InterpreterLoop.lean) follows the loop and
  [X86.Interpreter.Stage](X86/InterpreterStage.lean) describes its memory.
* [X86.ScriptHash.runScript](X86/ScriptHashRun.lean) covers all three
  EvalScript calls of VerifyScript.
* [X86.ScriptHash.copyStack](X86/ScriptHashSnapshot.lean) proves the copy
  of the script stack. [placeScript](X86/ScriptHashPlace.lean) and
  [holdScript](X86/ScriptHashHeld.lean) build the redeem script object.
* [X86.ScriptHash.programFalse](X86/ScriptHashProgram.lean) and
  [hashTest](X86/ScriptHashTest.lean) prove IsWitnessProgram, for scripts
  that are not one, and IsPayToScriptHash.
* [X86.ScriptHash.pushOnly](X86/CorePushOnly.lean) proves IsPushOnly from
  its linked bytes, for every script of at most 10,000 bytes.
* [X86.ScriptHash.slotSpendLibrary_covers](X86/ScriptHashLibrary.lean)
  shows that one library meets all contracts together.
* [X86.ScriptHash.Loaded.exists_scriptHashPubKey](X86/ScriptHashLoaded.lean)
  and `exists_scriptHashKeyHash` in the same module start the call in one
  concrete memory with the program image, the transaction and both scripts.
  No condition on the machine state remains. The module also shows outside
  functions that meet their contracts there.

The storage functions, SHA-256, RIPEMD-160, libsecp256k1 and memcmp are
contracts. The loaded examples for P2PK and P2PKH also show an allocator
that meets its contract. A script has at most 10,000 bytes. The static
variables of EvalScript and VerifyScript have been initialised by an earlier
call.

## Core CHECKSIG and P2SH spends on RV64

These theorems follow the linked RV64 code of the same functions. The
statements have the form of the x86-64 ones above.

* [RV64.CoreScriptHash.agree_scriptHashPubKey](RV64/CoreScriptHashAgree.lean)
  and `agree_scriptHashKeyHash` in the same module cover P2SH around P2PK
  and around P2PKH. A0 is one exactly if `scriptCheck` accepts. The status
  word is the code of the reference error.
* `agree_scriptHashAny` in the same module is the general P2SH form. The
  unlocking script and the redeem script may have any opcodes with a proof.
  [Runnable](RV64/CoreEvalRunnable.lean) states this condition.
* [RV64.CoreScriptHash.verifyBare](RV64/CoreBareVerify.lean) covers locking
  scripts that are not a script hash, with the P2SH and witness flags on or
  off, for scripts whose opcodes have a proof. The code that only these
  scripts reach is in [CoreBareCode](RV64/CoreBareCode.lean) and
  [CoreBareEnd](RV64/CoreBareEnd.lean).
* [RV64.CoreScriptHash.agree_legacy](RV64/CoreLegacyAgree.lean) covers every
  [legacy spend](Spend/LegacySpend.lean).
  [served_legacy](RV64/CoreLegacyLoaded.lean) starts the call in one concrete
  memory.
* [RV64.CoreEval.everyRuns](RV64/CoreEvalEvery.lean) collects the proofs of
  all 256 opcodes before tapscript, which `agree_legacy` uses. `commonRuns`
  in the same module covers every signature version, except for the three
  opcodes that check one signature.
* [RV64.CoreEval.dataRuns](RV64/CoreEvalSpendOpcodes.lean) proves the
  handlers of OP_RIPEMD160, OP_SHA1, OP_SHA256, OP_HASH160, OP_HASH256,
  OP_CHECKLOCKTIMEVERIFY and OP_CHECKSEQUENCEVERIFY, for every signature
  version. `spendRuns` in the same module adds OP_CHECKSIG and
  OP_CHECKSIGVERIFY before tapscript. Core's functions
  [CheckLockTime](RV64/CoreLockTimeCode.lean) and
  [CheckSequence](RV64/CoreSequenceCode.lean) are proved from their bytes.
* [RV64.CoreEval.sigAddRuns](RV64/CoreEvalSigAdd.lean) proves the handler of
  OP_CHECKSIGADD, which fails outside tapscript.
* [RV64.CoreScriptHash.Loaded.exists_scriptHashPubKey](RV64/CoreScriptHashLoaded.lean)
  and `exists_scriptHashKeyHash` in the same module start the call in one
  concrete [memory](RV64/CoreScriptHashLoadedLayout.lean) with the linked
  functions, the transaction and both scripts. No condition on the machine
  state remains.
* [RV64.CoreScriptHash.verifyScriptHash](RV64/CoreScriptHashVerify.lean)
  follows VerifyScript from entry to return.
  [runScript](RV64/CoreScriptHashRun.lean) covers its three EvalScript
  calls.
* [RV64.CoreEval.evalScript](RV64/CoreEvalScript.lean) proves EvalScript
  for every script whose opcodes have a proof.
  [evalSimple](RV64/CoreEvalSimple.lean) applies it to the opcodes of P2PK,
  P2PKH and P2SH.
* [RV64.CoreEval.arithmeticRuns](RV64/CoreEvalArithmetic.lean) proves the
  handlers of the opcodes that push or compute with numbers: OP_1NEGATE,
  OP_1 to OP_16, OP_DEPTH, OP_SIZE, the six unary and the thirteen binary
  arithmetic opcodes, and OP_WITHIN. This holds for every signature version,
  including tapscript. The stack is arbitrary and the script may continue
  with any opcode. A number operand of more than four bytes is excluded,
  because Core reports it with a C++ exception.
* [RV64.CoreScriptHash.copyStack](RV64/CoreScriptHashSnapshot.lean),
  [placeScript](RV64/CoreScriptHashPlace.lean) and
  [holdScript](RV64/CoreScriptHashHeld.lean) copy the script stack and
  build the redeem script object.
* [RV64.CoreScriptHash.programFalse](RV64/CoreScriptHashProgram.lean),
  [hashTest](RV64/CoreScriptHashTest.lean) and
  [pushOnly](RV64/CorePushOnly.lean) prove IsWitnessProgram, for scripts
  that are not one, IsPayToScriptHash and IsPushOnly.
* [RV64.CoreSpend.checkSig](RV64/CoreHelperLinked.lean) proves EvalChecksig
  for BASE and WITNESS_V0, with any script code, transaction, signature and
  key within the bounds.
  [evalChecksig](RV64/CoreHelper.lean) is the same result for any checker
  that meets a stated condition.
* [RV64.CoreLegacy.legacyHash](RV64/CoreLegacyJoin.lean) proves the legacy
  SignatureHash for every hash type.
* [RV64.CoreScriptHash.slotSpendLibrary_covers](RV64/CoreScriptHashLibrary.lean)
  shows that one library meets all contracts together.

The contracts are those of x86-64. RV64 also calls `__cxa_guard_acquire` to
ask if a static variable has been built. Its contract covers only variables
that have been built. Its first instruction is a fence, which the machine
model does not have.

If the witness rules are active, neither the locking script nor the redeem
script is a witness program in these theorems. The next section covers the
witness programs. The theorems exclude spends that stop at a number that is
too long.

## Core spends before Taproot on both architectures

These theorems cover bare scripts, P2SH, P2WPKH, P2WSH, both of them inside
P2SH, and witness programs without a rule. Only a native version 1 program of
32 bytes under the TAPROOT flag is left out. The scripts may use every opcode.

* [X86.ScriptHash.accept_beforeTaproot](X86/EarlySpendAgree.lean) and
  [RV64.CoreScriptHash.accept_beforeTaproot](RV64/CoreEarlySpendAgree.lean)
  show that VerifyScript accepts every such spend that `scriptCheck` accepts.
  They assume nothing about the scripts. The memory description
  [RowsInput](Core/RowsInput.lean) has room for 4,000,000 witness items. By
  [WitnessWeight](Spend/WitnessWeight.lean) a transaction in a block has fewer.
* `agree_beforeTaproot_every` in the same two modules gives the return value
  and the status word for valid and invalid spends. It leaves out the witness
  flag without the P2SH flag. Core reports a number that is too long with a C++
  exception, so the theorem uses the named assumption `Throws` about the
  exception runtime.
* The witness of an invalid spend may put more elements on the stack than one
  block of 56 KiB holds. EvalScript then moves the stack to a larger block.
  [StackGrowth](Core/StackGrowth.lean) counts the storage for this. The
  interpreter theorems allow 4,000,000 elements at the start.
* The caller supplies the BIP143 hashes only if a version 0 program runs and
  the witness is not empty. [RunsZero](Spend/EarlySpend.lean) states the first
  condition. Core prepares them in every such case.
* `agree_beforeTaproot` does without this assumption and leaves out spends that
  stop at a number that is too long. [EarlySpend](Spend/EarlySpend.lean) lists
  its conditions.
* [X86 served_beforeTaproot](X86/EarlySpendLoaded.lean) and
  [RV64 served_beforeTaproot](RV64/CoreEarlySpendLoaded.lean) start the call
  in one concrete memory with the program image, the transaction, both scripts
  and the witness. The output script may have up to 10,000 bytes, which is the
  limit of the rules, and the input script up to one MiB, because VerifyScript
  has to refuse the longer ones. [witness_fits](Core/WitnessValid.lean) shows
  that the witness of every valid P2WPKH and P2WSH spend has room as well.
  `served_beforeTaproot_every` adds the code, the text and the tables of the
  exception.
* [exists_beforeTaproot](RV64/CoreEarlySpendLoaded.lean) shows on RV64 that the
  assumptions about the allocator, the exception runtime and the other outside
  functions can hold together for each of these spends.
* [X86.Witness.runs_early](X86/WitnessEarly.lean) and
  [RV64.CoreWitness.runs_early](RV64/CoreWitnessEarly.lean) are the results
  for VerifyWitnessProgram alone. A program without a rule is accepted with
  every witness, and [programLater](RV64/CoreProgramLater.lean) follows that
  path through Core's test for anchor outputs.
* [witnessProgram_form](Spend/WitnessVersions.lean) shows that a witness
  program is one opcode for the version and one push. So VerifyScript can run
  it like any other script.

## Numbers that are too long on both architectures

A script number has at most four bytes, or five for the two timelock opcodes.
The constructor of `CScriptNum` throws a C++ exception for a longer one, and
EvalScript catches it and reports `SCRIPT_ERR_UNKNOWN_ERROR`. The theorems
below follow this path, so EvalScript has the result of the reference
interpreter for every script.

* [X86.Interpreter.Throwing](X86/Throwing.lean) and
  [RV64.CoreSpend.Throwing](RV64/CoreThrowing.lean) state the assumption about
  the C++ exception runtime. It covers `__cxa_allocate_exception`,
  `__cxa_throw`, `__cxa_begin_catch`, `__cxa_end_catch`, the constructor of
  `std::runtime_error`, `strlen` and, on x86-64, `memcpy`. A throw continues at
  the landing pad that the binary's own exception tables name, and it restores
  the registers that the frame records name. [Unwind](UnwindTable.lean) reads
  both from the program image.
* [X86.Interpreter.evalEvery](X86/InterpreterEvalNumber.lean) and
  [RV64.CoreEval.evalEvery](RV64/CoreEvalNumber.lean) prove EvalScript for
  every script before Taproot. The stack may have up to 4,000,000 items at the
  start.
* [X86.Interpreter.evalTapscriptEvery](X86/InterpreterTapNumber.lean) and
  [RV64.CoreEval.evalTapscriptEvery](RV64/CoreEvalTapNumber.lean) do the same
  for tapscripts. OP_CHECKSIGADD reads its number before the signature check.
* `runs_tapscript_every` in [X86](X86/CoreTapscriptLoop.lean) and
  [RV64](RV64/CoreTapscriptLoop.lean) gives the verdict of VerifyWitnessProgram
  for every script-path witness of the model, which bounds the number of items
  and the bytes of an item by 4,000,000. `WitnessFits.of_weight` in
  [WitnessWeight](Spend/WitnessWeight.lean) shows that every witness in a block
  within the weight limit is below these bounds.
* `throwing_exists` in [X86](X86/ThrowLoaded.lean) and
  [RV64](RV64/CoreThrowLoaded.lean) shows that the assumption can hold together
  with all others: the program image has the tables, and there is a library
  with an allocator that meets every contract.

## Every spend, Taproot included

[agree_every_four](Spend/EveryFour.lean) puts the four theorems below side by
side for one spend: each binary has a concrete memory in which it gives the
verdict of `scriptCheck`, with no condition on the machine state. On RV64 the
hash functions are the linked ones.
`judge_every_four` in the same file states this for every input of every
transaction in a block within the weight limit. The one bound on a script is
that each spent script has at most 10,000 bytes. Both nodes drop an output with
a longer script, so it is never a coin. The script of an input can have any
size. All four binaries refuse one with more than 10,000 bytes, and so does
`scriptCheck`. `accept_every_four` needs no limit on a spent script either: if
`scriptCheck` accepts all inputs of the transaction, then all four binaries
accept each of them.
[validate_every_four](Spend/EveryCaller.lean) says the same for the caller in
btcd's block validation. This caller passes the cached hashes of a transaction
with witness data and nil for every other transaction. It also passes btcd's
signature cache, and the code of this cache runs. No two inputs may spend the
same outpoint, which is a consensus rule.
[judge_every_cached](Spend/EveryCached.lean) also takes the caller in Core's
block validation. There the code of Core's signature cache runs on a table with
entries from valid signatures. One premise is about SHA-256: no input that the
run hashes for the cache has the digest of another one or the digest zero.

These theorems have no condition on the kind of spend. Both scripts may use
every opcode. The [handoff](../../../docs/next.md) lists all limits, among them
the transaction hashes that the caller must have prepared.

* [RV64.NewEngine.EngineCaller.agrees](RV64/EngineSpendAgrees.lean) follows a
  caller of btcd through NewEngine and Execute on RV64. It ends with two nil
  errors exactly if `scriptCheck` accepts. The scripts parse, have at most
  10,000 bytes and are not both empty.
  [EngineRefusesLong](RV64/EngineRefusesLong.lean) and
  [EngineRefusesParse](RV64/EngineRefusesParse.lean) reject the longer scripts
  and the ones that do not parse. A Taproot spend needs a source of the spent
  outputs. [every_example](RV64/ModelVerdict.lean) is one concrete state that
  meets all premises. [distant_refuses](RV64/ModelFar.lean) is one for an input
  script with more than 10,000 bytes, which btcd refuses.
* [X86.NewEngine.ScriptCaller.agrees](X86/EngineAgrees.lean) is the same
  statement on x86-64 for every pair of scripts, with any number of witness
  items. The caller can also pass no cached transaction hashes. NewEngine then
  computes them from the outputs that the caller's fetcher returns.
  [engine_agrees_example](X86/ModelEngineAgrees.lean) is one concrete state for
  a caller with cached hashes.
  [engine_agrees_late](X86/ModelEngineLate.lean) is one for a caller without
  them, for a transaction with one input. As on RV64, the witness is any one
  that fits in a block.
  [engine_agrees_hashing](X86/ModelEngineHashing.lean) takes any number of
  inputs. There a Taproot spend has no witness, as in a transaction without
  witness data. The callers in [ModelKeeperAgrees](X86/ModelKeeperAgrees.lean),
  [ModelKeeperLate](X86/ModelKeeperLate.lean) and
  [ModelKeeperHashing](X86/ModelKeeperHashing.lean) also pass a signature cache
  from NewSigCache. [engine_refuses_far](X86/ModelFar.lean) is the state for an
  input script with more than 10,000 bytes.
* [RV64.CoreScriptHash.agree_every](RV64/CoreEverySpendVerify.lean) gives the
  return value and the status word of Core's VerifyScript on RV64, and
  [X86.ScriptHash.agree_every](X86/EverySpendVerify.lean) does so on x86-64.
  The WITNESS flag comes with the P2SH flag. The witness has at most 4,000,000
  items of at most 4,000,000 bytes, which holds for every transaction in a
  block. The BIP341 hashes are needed only for a Taproot output with a witness
  that is not empty.
* `exists_every` on [RV64](RV64/CoreEverySpendLoaded.lean) and on
  [x86-64](X86/EverySpendLoaded.lean) is one concrete state that meets all
  premises. The state has room for each spend in a block within the weight limit
  if the output script has at most 10,000 bytes, as
  [LoadedBlock](Core/LoadedBlock.lean) shows.
* `agree_every_linked` on [RV64](RV64/CoreEverySpendLinked.lean) and on
  [x86-64](X86/EverySpendLinked.lean) gives the verdict of the consensus rule
  for the checker that bitcoind uses to validate blocks. The code of its
  signature cache runs too: the lookup, the storing of an entry, the moves of
  old entries and the ageing. Each entry of the table has to come from a valid
  signature. The theorem returns this condition for the next spend. No input that
  the run hashes for the cache may have the digest of another one or the digest
  zero. One thread runs, and the lock functions are contracts.
* VerifyScript cannot read or write the table. So its proof runs on a view of
  the memory without the table. [Hiding](Hiding.lean), [Linking](Linking.lean),
  [RV64.Blind](RV64/Blind.lean) and [X86.Blind](X86/Blind.lean) turn a run on
  the view into one on the full memory. [CacheLinked](RV64/CacheLinked.lean)
  puts the runs of the cache code in the place of the calls.
* `exists_every_linked` on [RV64](RV64/CoreEverySpendLinkedLoaded.lean) and on
  [x86-64](X86/EverySpendLinkedLoaded.lean) is one concrete state for each spend
  and each such table with 524,288 entries.

## Core's hash functions on RV64

The theorems about VerifyScript above assume contracts for SHA-256, SHA-1 and
RIPEMD-160. On RV64 the linked code of Core v28.0 now meets these contracts.

* [CoreEverySpendHashed](RV64/CoreEverySpendHashed.lean) has the final theorem.
  `served_hashed` covers every spend. Its library has no contract for a hash
  function. `exists_hashed` gives a memory and outside functions that meet all
  premises.

* `leads_service` in [CoreSha256/Services](RV64/CoreSha256/Services.lean) covers
  the constructor, Reset, Write and Finalize of CSHA256, WriteCompactSize and
  the serializer for outputs. `leads_service` in
  [CoreShortHash/Services](RV64/CoreShortHash/Services.lean) covers the
  constructor, Write and Finalize of CSHA1 and CRIPEMD160.
* The three block functions have 15,106, 9,162 and 6,794 bytes. Lean's kernel
  runs their code on [expressions](Reflect/Expr.lean) and compares the result
  with the compression function in `BtcLean/Crypto`. See
  [CoreSha256/Transform](RV64/CoreSha256/Transform.lean),
  [CoreRipemd160/Transform](RV64/CoreRipemd160/Transform.lean) and
  [CoreSha1/Transform](RV64/CoreSha1/Transform.lean).
* `Assumed.hashed` in [CoreHashedRun](RV64/CoreHashedRun.lean) replaces the
  contracts by the code in every proof about a run.
* `exists_linked_hashed` in
  [CoreEverySpendLinkedHashed](RV64/CoreEverySpendLinkedHashed.lean) runs the
  linked code of the signature cache and of the hash functions together, on one
  concrete state for each spend and each honest table.
  [CacheHashed](RV64/CacheHashed.lean) puts the hash functions into the run on
  the full memory. The premise about SHA-256 only speaks about states that the
  real run reaches.

The code calls `memcpy` of the C library and the two byte swaps of libgcc.
These are not part of the executable. Their contracts are in
[CoreSha256/Helpers](RV64/CoreSha256/Helpers.lean). The pointer to the block
function of SHA-256 has the value that the loader stores, and nothing changes
it later. On RV64 Core has only this one block function.
[reflected.go](../../../Verification/ISA/reflected.go) compares the code, the
tables of the padding and this pointer with the pinned executable.

## Core's hash functions on x86-64

On x86-64 the linked code of Core v28.0 also meets the contracts for SHA-256,
SHA-1 and RIPEMD-160.

* [CoreEverySpendHashed](X86/CoreEverySpendHashed.lean) has the final theorem.
  `served_hashed_cached` covers every spend, with or without a signature cache.
  Its library has no contract for a hash function.
  `exists_hashed_cached` gives outside functions that meet the other contracts.
* `exists_linked_hashed` in
  [EverySpendLinkedHashed](X86/EverySpendLinkedHashed.lean) runs the linked code
  of the signature cache and of the hash functions together, on one concrete
  state for each spend and each honest table. [CacheHashed](X86/CacheHashed.lean)
  puts the hash functions into the run on the full memory.
  `judge_every_cached` in [EveryCached](Spend/EveryCached.lean) uses this for
  Core.
* [HashLoaded](X86/HashLoaded.lean) shows that the concrete memory holds the
  block functions of the hashes, their tables and the pointer to the SHA-256
  block function.
* The stack guard at 0x6028 is not writable in this memory
  ([VerifySequencePoolLayout](X86/VerifySequencePoolLayout.lean)). The hash
  functions compare their frames with it.
* The pointer to the SHA-256 block function has the value of the loader. Core
  replaces it at the start on a processor with SHA or AVX2 instructions. These
  theorems do not cover the other block functions.

## btcd's hash functions

The theorems about btcd assumed contracts for its hash functions. On both
processors the linked code of btcd now meets these contracts. `validated` in
[EveryCaller](Spend/EveryCaller.lean) states the verdict on every spend with that
code.

On x86-64, `Agrees.placed` in [ModelImplemented](X86/ModelImplemented.lean) turns
a theorem about the contracts into one about the linked code, `Agrees.implements`
in [EngineImplemented](X86/EngineImplemented.lean) replaces the contracts in any
theorem about NewEngine and Execute, and `split_services` in
[HashServices](X86/HashServices.lean) meets the contracts with the replies of the
code. The functions themselves are in `X86/GoSha256`, `X86/GoSha1`,
`X86/GoRipemd160` and `X86/GoHash160`.

On RV64:

* `hashing_code` in [ModelImplemented](RV64/ModelImplemented.lean) is the final
  theorem. It covers every spend in range, for a caller with cached hashes and
  for one without them. Its memory holds the code of the hash functions, and its
  library is only the Go runtime with the functions for keys and signatures.
* `AgreesLate.implements` in [EngineImplemented](RV64/EngineImplemented.lean)
  replaces the contracts by the code in every such theorem about NewEngine and
  Execute, and `implement` in [HashImplemented](RV64/HashImplemented.lean) does so
  for a single run.
* `leads_hash160` in [GoHash160/Hash](RV64/GoHash160/Hash.lean) covers
  `scriptcrypto.Hash160`, the function that hashes a public key.
* `leads_single` in [GoSha256/Single](RV64/GoSha256/Single.lean) covers
  `crypto/sha256.Sum256`: the result is the SHA-256 hash in `BtcLean/Crypto`.
  `leads_single` in [GoSha1/Single](RV64/GoSha1/Single.lean) covers
  `crypto/sha1.Sum`, and `leads_single` in
  [GoRipemd160/Single](RV64/GoRipemd160/Single.lean) covers
  `scriptcrypto.Ripemd160`.
* `leads_write` in [GoSha256/Write](RV64/GoSha256/Write.lean), `leads_reset` in
  [GoSha256/Reset](RV64/GoSha256/Reset.lean) and `leads_sum` in
  [GoSha256/Sum](RV64/GoSha256/Sum.lean) cover the methods of the digest. If the
  prefix of Sum is nil, the method calls `runtime.growslice`.
  [GoSha256/Fresh](RV64/GoSha256/Fresh.lean) covers the code up to this call
  and the code after it.
* The directories [GoSha1](RV64/GoSha1) and [GoRipemd160](RV64/GoRipemd160) also
  cover the methods of the other two digests. The proof about Sum of RIPEMD-160
  needs an empty slice with room for the hash, as `Ripemd160` passes it.
* `leads_block` in [GoSha256/BlockEnds](RV64/GoSha256/BlockEnds.lean),
  [GoSha1/Block](RV64/GoSha1/Block.lean) and
  [GoRipemd160/Block](RV64/GoRipemd160/Block.lean) cover the block functions. The
  rounds are checked by [WideStretch](RV64/Reflect/WideStretch.lean). It also
  follows loops with a counter and lookups in constant tables.
* `leads_move` in [GoMove/Move](RV64/GoMove/Move.lean) covers `runtime.memmove`.

[reflected.go](../../../Verification/ISA/reflected.go) compares the code of the
block functions and their tables with the pinned executable.
[blocks.tsv](../../../Verification/ISA/blocks.tsv) selects the other functions.

## Block validation: headers of Bitcoin Core on RV64

The proofs about the functions that validate blocks are in
[RV64/Chain](RV64/Chain) and [X86/Chain](X86/Chain). The
[map](../../../docs/block-validation.md) lists every function with its theorem.
The largest result about headers is about AcceptBlockHeader on RV64.

* [HeaderIndexAt](RV64/Chain/HeaderIndexAt.lean) describes the tree of all
  headers in memory: the hash table, one entry for each header with its total
  work, the best entry, and two sets of entries.
* [leads_addToBlockIndex](RV64/Chain/AddToBlockIndex.lean) adds one header. The
  new tree has one entry more, and all others are as before.
* [leads_acceptBlockHeader](RV64/Chain/AcceptBlockHeader.lean) covers every path
  of AcceptBlockHeader, given the log functions and the allocator.
  [HeaderOutcome.rule](RV64/Chain/AcceptBlockHeader.lean) says that a new header
  that Core accepts satisfies `headerRule` on top of the branch of its previous
  header.
* [Refusal](RV64/Chain/AcceptHeader/Refusal.lean) has the code and the reason of
  each rejection.

Core skips the search for a failed ancestor when the previous entry is fully
valid. The theorem says nothing about failed ancestors in that case.

## Block validation: the best chain of Bitcoin Core on RV64

FindMostWorkChain picks the block that becomes the tip of the active chain. The
proofs are in [RV64/Chain/Tips](RV64/Chain/Tips) and
[RV64/Chain/MostWork](RV64/Chain/MostWork).

* [Usable](RV64/Chain/MostWork/Usable.lean) says when a node can follow a
  candidate: the node has all blocks from the active chain up to it, and none of
  them has the flag of a failed block.
* [leads_findMostWork](RV64/Chain/MostWork/FindMostWork.lean) says that the
  program returns the candidate that `PreferredWithTieBreak` picks among these
  candidates, or null if there is none. Work decides. The arrival number and then
  the address decide between candidates with the same work.
* [Narrowed](RV64/Chain/MostWork/Narrowed.lean) says that the program removes
  only candidates that the node cannot follow, and that it marks only entries
  that the node cannot follow.

The theorem assumes that the node has stored the blocks of all candidates. A node
that deletes old blocks can take another path of the program, which is not proved
yet.

The functions that move the active chain are in
[RV64/Chain/Active](RV64/Chain/Active).

* [leads_findFork](RV64/Chain/Active/FindFork.lean) finds the last block that a
  branch and the active chain have in common.
* [leads_setTip](RV64/Chain/Active/SetTip.lean) makes the array of the active
  chain the path to a new tip. The program may need a larger block of memory
  ([leads_chainGrow](RV64/Chain/Active/ChainGrow.lean)).
* [leads_tryAddTip](RV64/Chain/Active/TryAddTip.lean) adds an entry to the
  candidates, unless it comes before the tip.
  [leads_pruneTips](RV64/Chain/Active/PruneTips.lean) removes the candidates that
  come before the tip, and it keeps all others.
* [leads_activeState](RV64/Chain/Active/ActiveState.lean) takes the lock
  `cs_main` and reads the pointer to the active chain state. The contract of the
  lock functions is for a thread that already holds the lock.

ActivateBestChainStep moves the active chain to the branch of the best candidate.
The proof is in [RV64/Chain/Step](RV64/Chain/Step).

* [leads_activateStep](RV64/Chain/Step/ActivateStep.lean) says that the program
  disconnects the blocks above the last block that the active chain and the
  branch have in common. Then it connects blocks of the branch. It stops when the
  new tip has more work than the old tip, at the end of the branch, or at a block
  that does not connect.
* [Advanced](RV64/Chain/Step/Advanced.lean) describes the new active chain and
  the candidates that remain. A failed block has the flag of a failed block, and
  the program removes it from the candidates.
* [StepDone](RV64/Chain/Step/StepDone.lean) describes the memory after the
  return.

[StepCalls](RV64/Chain/Step/StepCalls.lean) states what the step needs from
ConnectTip and DisconnectTip, and from the functions that update the pool of
waiting transactions, the warnings and the counters of references. ConnectTip is
not proved yet. The theorem says nothing about a system error, such as a failed
read from the disk.

DisconnectTip takes the last block from the active chain. The proof is in
[RV64/Chain/Tip](RV64/Chain/Tip).

* [leads_disconnectTip](RV64/Chain/Tip/Disconnect.lean) says that the program
  removes the effect of the block from the set of coins, adds the transactions of
  the block to the pool for disconnected blocks, and makes the entry before the
  tip the new tip. It returns true, and the verdict of the caller stays as it was.
  `disconnect_removes` in the same file gives ActivateBestChainStep what it needs.
* [TipRun](RV64/Chain/Tip/TipRun.lean) describes a program that has ranges of
  memory of its own and lends some of them to the functions of the node.
  [TipPhase](RV64/Chain/Tip/TipPhase.lean) describes the time when the set of
  coins belongs to another chain than the active one.

[TipCalls](RV64/Chain/Tip/TipCalls.lean) and [UndoCalls](RV64/Chain/Tip/UndoCalls.lean)
state what the program needs from the functions that it calls. Examples are
DisconnectBlock, the coin view, the read of a block, and FlushStateToDisk. They
also assume that the node has no prune locks and that the log for time
measurements is off.

## Core's secp256k1 functions on RV64 (work in progress)

The theorems about VerifyScript above assume contracts for the functions of
libsecp256k1. These contracts are being replaced by proofs about the linked
code against the definitions in `BtcLean/Crypto`. For four functions, the
public key parser, the parser of x-only keys, the compact signature parser and
the normalization of a signature, this is done: the spend theorems of
[CoreEverySpendParsed](RV64/CoreEverySpendParsed.lean) assume no contract for
them. The two signature checks and the check of a tweaked key still have
contracts. So far there are theorems for the following functions. A function
with calls takes the statements about the called functions as premises.

* Conversions between bytes, field elements and scalars:
  [Bytes](RV64/CoreSecp/Bytes.lean).
* Field products, squares, reductions and tests for zero:
  [FieldMultiply](RV64/CoreSecp/FieldMultiply.lean),
  [FieldNormalize](RV64/CoreSecp/FieldNormalize.lean) and
  [FieldZero](RV64/CoreSecp/FieldZero.lean). Square roots:
  [FieldSqrt](RV64/CoreSecp/FieldSqrt.lean).
* Scalar addition, negation, product and reduction:
  [ScalarArithmetic](RV64/CoreSecp/ScalarArithmetic.lean).
* Point doubling and addition: [GejDouble](RV64/CoreSecp/GejDouble.lean),
  [GejAdd](RV64/CoreSecp/GejAdd.lean) and
  [GejAddRatio](RV64/CoreSecp/GejAddRatio.lean).
* The point with a given x coordinate: [GeSetXo](RV64/CoreSecp/GeSetXo.lean).
* The stored form of public keys: [Storage](RV64/CoreSecp/Storage.lean).
* The parser for x-only public keys:
  [XOnlyParse](RV64/CoreSecp/XOnlyParse.lean). It also takes a statement about
  `memset` as a premise.
* The parser for compressed, uncompressed and hybrid public keys:
  [PubkeyParse](RV64/CoreSecp/PubkeyParse.lean). On the 32 or 64 bytes after
  the tag byte, its result is the SEC1 parser of `BtcLean/Crypto`. It also
  takes a statement about `memset` as a premise.
* The parser for compact signatures and the normalization to a low second
  scalar: [ParseCompact](RV64/CoreSecp/ParseCompact.lean) and
  [Normalize](RV64/CoreSecp/Normalize.lean). They also take a statement about
  `memcpy` as a premise.

For these four functions there is also the statement that the spend theorems
assume: the linked code returns the reply of the library contract, with the
representations `secpPoint` and `secpSig`
([KeyServed](RV64/CoreSecp/KeyServed.lean),
[XOnlyServed](RV64/CoreSecp/XOnlyServed.lean),
[CompactServed](RV64/CoreSecp/CompactServed.lean) and
[NormalizeServed](RV64/CoreSecp/NormalizeServed.lean)). These statements need
the code and constants of the functions in memory. Of the C library they need
only the contract of `memcpy` and `memset` that the spend theorems already
assume ([CLibraryServed](RV64/CoreSecp/CLibraryServed.lean)). The contracts of
the parsers ask a little more of a call than before: the result object can be
read, and for a public key 65 bytes can be read at the key, whatever its
length. The spend theorems prove this for their calls.

`served_parsed` and `exists_parsed` in
[CoreEverySpendParsed](RV64/CoreEverySpendParsed.lean) are the spend theorems
with this linked code and the linked hash functions. The image of the caller has
the code and the constants of the parsers
([CoreParsersLoaded](RV64/CoreParsersLoaded.lean)), so no premise about memory
remains. The contracts that are left are in `Unparsed`
([CoreParsedRun](RV64/CoreParsedRun.lean)). The objects are the little-endian
words that the linked code writes, and `faithful_linked` proves that equal
objects mean equal values. To fit the tables of the linked code, the caller's
memory has no readable byte at address 0.

The method runs the code on symbolic words ([Tape](Tape/)) and checks the
resulting equations and bounds ([Secp](Secp/)).
[reflected.go](../../../Verification/ISA/reflected.go) compares the bytes of
the functions with the pinned executable.
