# Core Script helper contracts

Both Linux builds pass the iterator by reference and the end pointer
by value. A call may fail after advancing the iterator. The opcode
output starts at OP_INVALIDOPCODE and changes only on success.

Checked claims:

* [CheckerFields](CheckerFields.lean) identifies the transaction
  pointer, selected input, amount and null cache in both Linux builds.
  Its `framed` theorem preserves those reads across disjoint writes.
* [Legacy.fields_of_weight](LegacyImage.lean) obtains the selected
  coin from the ordered list. Keeping the checker fields and reserved
  transaction area gives the original [header](LegacyHeader.lean)
  and [all input and output records](LegacyBody.lean).
  The [script ranges](LegacyScripts.lean) are disjoint and aligned
  to 16 bytes. Even empty scripts have their own space.
  [Legacy.BodyAt.finality](LegacyFinality.lean) recovers the heap
  used by both finality proofs. The same caller bytes can therefore
  supply the input sequence to finality and legacy signature hashing.
* [Legacy.HeaderAt.version_copy](LegacyVersion.lean) recovers the
  first four bytes of the legacy preimage from the version word.
  [Sha.rounds_extend](ShaAppend.lean) splits the complete blocks at
  a write boundary. [Sha.Buffered.extend](ShaExtend.lean) uses the
  old words, count and pending bytes to represent the concatenated
  message when the total length fits in 64 bits. Finalizing this
  receiver gives the SHA-256 state for the entire message.
* [Legacy.Readback.readBody](LegacyReadback.lean) recovers the original
  stripped transaction from memory and its header address. The
  [record reader](LegacyReadbackRecord.lean) handles both inline and
  external scripts. `unique` proves that two bounded bodies represented
  at that address in the same memory coincide.
* [Legacy.Readback.encoded](LegacyEncoded.lean) recovers the legacy
  preimage when the processed script uses its ordinary wire encoding.
  `singleMissing` gives the constant one without reading that script.
  [Legacy.Readback.agrees_of_weight](LegacyEncodedKeyHash.lean) proves
  the matching P2PKH verdict with flags clear from a preserved checker,
  two represented pushes and the script after signature deletion.
  [Legacy.Readback.sameSignatureTest](LegacyEncodedAgreement.lean)
  equates the signature tests computed on Core and btcd memory. The
  linked paths still have to establish those views and return the result.
* [Legacy.caller_kept](LegacyCaller.lean) shows that before installing
  the unlocking script, both targets can load their own linked images
  over the same transaction without changing its bytes or checker fields.
* [SecpParse](SecpParse.lean) specifies the two parser replies used
  before lax DER parsing. `failed` and `parsed` fix the code and all
  64 output bytes for each SEC1 input and opaque point representation.
  `ZeroResult.scalars` restricts compact initialization to two zero
  scalars, a successful return and an all-zero output object. These
  are functional contracts. The caller must check the linked entry,
  context, input, output, permissions and return frame separately.
* [StrictFields](SecpStrictFields.lean) records both payloads of
  every strictly encoded signature, including zero and out-of-range
  integers. [StrictFields.parse](SecpStrictResult.lean) relates the
  retained compact fields to the original parser. The
  [response proof](SecpStrictReadback.lean) gives ECDSA rejection
  for either zero or a range failure.
* [SecpParse.ShortPair](SecpShortPair.lean) records the significant
  bytes and leading zero count of each short-form DER integer.
  [The framing proof](../Spend/KeyHashShortFields.lean) covers every
  strict signature that passes the independent parser. Each significant
  part has 1 through 32 bytes. [The object proof](SecpShortReadback.lean)
  transfers the measured compact replies to the original DER bytes.
* [SecpParse.Faithful.composed](SecpReadback.lean) connects the parser
  outputs to normalization and ECDSA. The two [32-byte fields](SecpPair.lean)
  give the compact input. With a [faithful object representation](SecpObjects.lean),
  both subsequent calls read the same point and scalars, even if the
  service replies use different witnesses. Verification gives the
  independent result for the original key, DER body and digest.
  `Faithful.responses` supplies replies for every parsed key, in-range
  pair and 32-byte digest. The big-endian example shows that the
  representation laws are consistent. It makes no claim about the
  internal byte order of the pinned library.
* [Legacy.Readback.resultTest_eq](LegacyResult.lean) reads the key,
  shortened signature and 32 bytes at the returned digest pointer
  from one memory. Given the exact legacy digest bytes, the functional
  ECDSA check on those operands equals the independent clear-flags
  Script verdict. Each target must establish the return and the bytes.
* [Legacy.Readback.checkLocal_eq](LegacyLocal.lean) proves that the
  copied SEC1 key, shortened signature and separate hash type give
  exactly the test on the two original stack items. The first copied
  byte determines how many key bytes to read. This result compares
  functional tests at the hash call. Both linked callees and the
  enclosing return still need execution proofs.
* [Legacy.Loader.keeps](LegacyLoader.lean) preserves the checker
  arguments and transaction arena when the split caller loads its
  own segments and scriptSig page. A zero fallback gives the original
  memory. [Legacy.Loader.Entry.reads](LegacyLoaderEntry.lean) recovers
  the two scripts, selected index, amount, cache and full stripped body
  through the actual argument registers. The virtual table pointer
  remains in the first eight bytes of the checker, alongside those
  arguments in the same memory.
* [StackItems](StackItems.lean) records the address and bytes of
  each nonempty payload in push order. [Owned.append](StackItemsOwned.lean)
  and [Contents.append](StackItemsAppend.lean) extend the stack after
  either a relocation or an insertion into spare capacity.
  [Owned.release and Contents.released](StackItemsRelease.lean)
  let the destructor release the first item while preserving the
  array and the remaining items.
  [Owned.withReader and Owned.afterInsert](StackItemsBuffer.lean)
  keep the reader allocation separate from the current stack as
  either allocation changes.
* [ScriptRange](ScriptRange.lean) proves in `distance`, `signed`,
  `subw` and `unsigned` that the two machines see the remaining length
  when the range does not wrap and has fewer than 2³¹ bytes.
* `ReadResult.empty` describes exhaustion. `ReadResult.short` consumes
  just the opcode on a truncated field. `Payload.short` consumes the
  opcode and complete field on a short payload. `Payload.complete` and
  `ReadResult.next` account for all pushed bytes and identify the exact
  suffix returned by `Token.read`.
* [Area](Area.lean) proves in `Separate.reset`, `Fields.advance`,
  `Fields.commit` and `Fields.scratch` that each output store preserves
  the other field. `Layout.mapped` and `Layout.view` recover the code
  and script outside the writable regions.
* [RV64](../RV64/GetOpPayload.lean) and [x86-64](../X86/GetOpPayload.lean)
  each prove `GetOp.payload`. Given a decoded length and null data
  output, the linked comparison reaches the guard check with the
  specified iterator, opcode and result. On RV64 a length with bit 31
  set sign-extends to a large unsigned word, which fails the check.
  On x86-64 the code checks the sign bit of the pointer difference
  before comparing the two unsigned 32-bit quantities.
* [RV64](../RV64/GetOpField.lean) and [x86-64](../X86/GetOpField.lean)
  prove `GetOp.prefixed` for all three PUSHDATA widths. RV64 copies the
  two- and four-byte fields to SP+18 and SP+20 before reloading.
  Both slots are naturally aligned for an ABI-aligned stack pointer.
  x86-64 reads them directly from the script. Both paths check for a
  short field before advancing over it.
* [RV64](../RV64/GetOpBody.lean) and [x86-64](../X86/GetOpBody.lean)
  prove `GetOp.body` for every unread suffix. Starting at the store of
  OP_INVALIDOPCODE, the linked code handles an empty range, a single
  opcode, a direct push or one of the three prefixed pushes. It reaches
  the guard check with the exact cursor and opcode on every path.
* [ReaderFrame](ReaderFrame.lean) proves in `Entry.layout`, `Entry.slot`
  and `Kept.preserved` that the body sees the original inputs and leaves
  the saved registers and guard intact. The whole call preserves reads
  outside its frame and the two output fields.
* [RV64](../RV64/GetOp.lean) and [x86-64](../X86/GetOp.lean) prove
  `GetOp.returns_getScriptOp` from the relocated entry through the return
  instruction. Each proof follows the guard comparison, restores the
  saved registers and returns the result of the reader body. RV64
  restores the link and stack pointer. On x86-64 the return pops the
  caller's original stack word.
* [RV64.GetOp.checked_getScriptOp](../RV64/GetOpNull.lean) checks
  every fetch and data access through return when the data output
  is null. The [parser permissions](../RV64/GetOpParseAccess.lean)
  cover the script bytes and the temporary length at SP+18 or SP+20.
* [RV64](../RV64/GetOpAlloc.lean) and [x86-64](../X86/GetOpAlloc.lean)
  prove `GetOp.alloc` and `GetOp.release` inside the vector growth path.
  The first call asks for the length of the push. The second passes the
  old buffer and its capacity when that pointer is non-null. Each proof
  identifies the relocated helper, return PC, arguments and stack writes.
  The proofs end before the helper runs.
* [RV64](../RV64/GetOpFresh.lean) and [x86-64](../X86/GetOpFresh.lean)
  prove `GetOp.afterAlloc` starting at the return address of operator
  new, given the new pointer, preserved registers and two saved words.
  The linked reader copies the entire push before it tests the old
  pointer.
* [RV64](../RV64/GetOpInstall.lean) and [x86-64](../X86/GetOpInstall.lean)
  prove `GetOp.skipRelease` when the old pointer is null and
  `GetOp.afterRelease` from the delete continuation with the saved
  operands intact. Both lead to `GetOp.install`, which writes all three
  fields and reaches the cursor update. [Install](Install.lean) proves
  in `install_holds` that the resulting vector exposes the new buffer
  with length and capacity equal to the copied byte count.
* [Heap](Heap.lean) and [HeapImage](HeapImage.lean) describe the
  protected bytes. `Fresh.apart` separates the fresh range from every
  live range. `Preserved.copy` and `Image.after` keep the mapped symbols
  available across the copy. `save_words`, `push_words` and `reload`
  recover the two local spills after the runtime responds.
* [RV64](../RV64/GetOpRuntime.lean) and [x86-64](../X86/GetOpRuntime.lean)
  specify `GetOp.Allocator` and `GetOp.Releases` at the mapped helper
  entries. Each `call` lemma uses the corresponding contract to extend
  a finite instruction trace by one external response.
* [RV64](../RV64/GetOpGrowth.lean) and [x86-64](../X86/GetOpGrowth.lean)
  prove `GetOp.growth` from a reached capacity decision that requires
  a new buffer. `grow` calls operator new and copies the payload.
  `releaseOld` handles the null branch and the sized delete call.
  The result at the cursor update gives the new header, the exact
  pre-call source bytes in the new buffer and preservation of live
  reads outside the call slots and header.
* [Output](Output.lean) models the three pointers in the optional
  byte vector. `Header.reset` and `reset_layout` prove that the reader
  clears its length and preserves its allocation, the cursor, script
  and mapped code. `Header.kept` preserves all three pointers through
  the parser's stores.
* [RV64](../RV64/GetOpClear.lean) and [x86-64](../X86/GetOpClear.lean)
  prove `GetOp.parseVector` from the invalid opcode store. The same
  `parse`, `parsePrefixed` and `parsePayload` proofs cover both output
  modes. A non-null vector is cleared even on exhaustion or truncation.
  A complete push reaches the capacity check with the exact payload
  address, length and opcode.
* [Copy](Copy.lean) proves in `Prefix.advance` that a store extends
  the matching prefix and leaves disjoint reads intact. `Prefix.contents`
  identifies the copied bytes with the first n input bytes. The caller
  supplies n and proves it fits. `run` composes one finite trace per index.
* [RV64](../RV64/GetOpCapacity.lean) and
  [x86-64](../X86/GetOpCapacity.lean) prove `GetOp.capacity`. Given
  the cleared vector, the linked code selects growth if the payload
  exceeds capacity. A zero-length push skips the copy and a positive
  length that fits reaches the loop for the existing buffer.
* [RV64](../RV64/GetOpCopy.lean) and [x86-64](../X86/GetOpCopy.lean)
  prove `GetOp.copyReuse` and `GetOp.copyGrowth` for positive lengths
  below 2³¹, with destination bytes disjoint from code and source.
  The first loop reaches the finish update. The second reaches the test
  of the old buffer pointer. Both produce the exact source bytes.
* [Filled](Filled.lean) proves in `Filled.holds` that the decoded
  length selects the bytes of the token. The finish pointer counts
  those bytes. [Space](Space.lean) states the disjointness conditions.
  `span` relates the length to the source range. `Space.layout` recovers
  the linked code and input after the vector stores.
* [RV64](../RV64/GetOpReuse.lean) and [x86-64](../X86/GetOpReuse.lean)
  prove `GetOp.reuse` up to the iterator update for every push that fits,
  including the empty push.
* [RV64](../RV64/GetOpRoom.lean) and [x86-64](../X86/GetOpRoom.lean)
  prove `GetOp.bodyWithRoom` from the invalid opcode store to the
  guard check. The result covers every represented suffix for which
  the returned data fit. The vector contains exactly the returned data
  on success and is empty on failure. Disjoint reads retain their values.
* [VectorFrame](VectorFrame.lean) proves in `Space.savedHeader`,
  `Space.slot` and `Space.preserved` that the caller saves and vector
  writes preserve each other and all disjoint reads.
* [RV64](../RV64/GetOpVector.lean) and [x86-64](../X86/GetOpVector.lean)
  prove `GetOp.returns_withRoom` for all represented ranges where the
  caller provides room for the token data. They share `GetOp.enter` and
  `GetOp.leave` with the null-output proofs. The guard matches, the
  caller is restored, and the output vector uses the original allocation.
* [VectorLive](VectorLive.lean) records the caller's live ranges.
  `Live.slot` locates the saved registers above the scratch area.
  `Space.image` preserves the linked helper images up to the first call.
* [VectorFlow](VectorFlow.lean) proves that the original caller recovers
  every protected read in `Kept.retained`. The actual copied bytes
  equal the payload of the token in `grown_data`.
* [RV64](../RV64/GetOpExpand.lean) and [x86-64](../X86/GetOpExpand.lean)
  prove `GetOp.expand` from the parser result through the growth branch
  and both reference writes up to the guard check.
* [RV64](../RV64/GetOpResult.lean) and [x86-64](../X86/GetOpResult.lean)
  prove `GetOp.returns_vector` from entry through the return instruction.
  The caller recovers its saved registers, the exact cursor, opcode and
  result, and a vector containing the parsed bytes. The reader keeps
  the buffer if the data fit, including every failed read. Otherwise
  it returns a fresh buffer under the two allocation contracts above.
* [Count](Count.lean) proves in `classify` that the unsigned range
  comparisons recognize both pairs of signature opcodes and the 16
  small positive integers. `addS`, `addZ` and `precise` prove the
  register arithmetic. `exactCount` proves both representations give
  the natural count when 20 times the byte length is less than 2³¹.
* [RV64](../RV64/SigOpIncrement.lean) and
  [x86-64](../X86/SigOpIncrement.lean) prove `SigOps.increment`.
  Given a successful reader call and its four-byte opcode, each
  counter adds `opcodeSigOps` modulo 2³². The result covers both
  accuracy flags and every previous opcode.
* [Storage](Storage.lean) relates the prevector's size word and its
  inline or external bytes to the end pointer. `Storage.endAt` and
  `EndAt.after` recover this pointer across calls. `Count.externalS`
  and `Count.externalZ` account for the 29-byte size bias, even if the
  stored size sets bit 31.
* [CounterFrame](CounterFrame.lean) proves in `Site.entry`, `changes`
  and `Site.after` that the reader can write its own frame and both
  output fields while preserving the caller's guard, script object
  and both images. `suffix` keeps each shorter suffix disjoint.
* [RV64](../RV64/SigOpLoop.lean) and [x86-64](../X86/SigOpLoop.lean)
  prove `SigOps.loop` from a tested iterator up to the guard check.
  `SigOps.call` invokes the linked reader. `SigOps.first` and
  `SigOps.next` test the cursor against the end. At exhaustion or
  the first failed read the low word holds the incoming count plus
  `sigOpCountFrom` on the remaining bytes.
* [CounterContext](CounterContext.lean) proves in `Context.ready`,
  `savedWord` and `combined` that the counter can initialize its
  iterator, keep its saved caller through every nested read and
  preserve disjoint memory throughout the call.
* [RV64](../RV64/SigOps.lean) and [x86-64](../X86/SigOps.lean)
  prove `SigOps.returns_word` over the represented prevector and
  both accuracy modes. The result is the low 32 bits of `sigOpCount`,
  sign-extended on RV64 and zero-extended on x86-64. Under the size
  bound above, `SigOps.returns_getSigOpCount` gives the exact count.
  Both proofs check the saved guard and retire the return instruction.
* [RV64.SigOps.checked_word](../RV64/SigOps.lean) checks the counter
  and every nested call to the reader with one permission map.
  [Access.callee](../RV64/SigOpCall.lean) supplies the 112-byte reader
  frame and the cursor and opcode slots inside the 128-byte caller
  frame. [loopWithAccess](../RV64/SigOpLoop.lean) carries the readable
  suffix through each successful token. `checked_getSigOpCount`
  returns the exact count under the same size bound.
* [RV64.GetOp.checked_withRoom](../RV64/GetOpVector.lean) checks
  every access in the reader when its data fit in the existing buffer.
  [RV64.GetOp.checked_vector](../RV64/GetOpCheckedResult.lean) also
  covers growth. [GetOp.checkedExpand](../RV64/GetOpCheckedExpand.lean)
  ties the allocated pointer to the data, header and final opcode.
  The only permitted responses are at the mapped allocator and, for
  a non-null old buffer on growth, the mapped sized delete.
* [Preserved.empty](EmptyVector.lean) proves that an unallocated
  vector with an empty result preserves every byte of its header.
  [Eval.readFailed](../RV64/EvalReaderFailed.lean) uses this fact
  to restore the interpreter frame after a truncated push.

Why it matters: GetSigOpCount calls GetScriptOp with a null data
output and must skip pushed bytes that look like signature opcodes.
The reader proofs cover this mode on both targets. They
assume a represented input range, separation of the writable regions
from the code, script and live guard, and the stated ABI conditions.
An interpreter can also request the pushed data. For that mode the
caller must identify live ranges, supply the linked helper images
and satisfy the allocator contracts on growth. Full access checks
for the x86-64 counter and vector return remain open.
