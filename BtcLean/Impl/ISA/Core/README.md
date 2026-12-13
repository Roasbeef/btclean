# Core Script helper contracts

Both Linux builds pass the iterator by reference and the end pointer
by value. A call may fail after advancing the iterator. The opcode
output starts at OP_INVALIDOPCODE and changes only on success.

Checked claims:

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

Why it matters: GetSigOpCount calls GetScriptOp with a null data
output and must skip pushed bytes that look like signature opcodes.
The two body proofs cover this mode. They leave the prologue and
the guard check through return to the calling convention proofs.
