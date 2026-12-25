import BtcLean.Impl.ISA.RV64.CoreGuard
import BtcLean.Impl.ISA.RV64.CoreHelperFrame
import BtcLean.Impl.ISA.RV64.CoreOperand
import BtcLean.Impl.ISA.ScriptGrowth

/-!
  # A call to RV64 EvalChecksig

  The interpreter passes the two operands, the script code after the last
  OP_CODESEPARATOR, the flags, the checker, the signature version and two
  result pointers. This module states what the registers and the memory
  must hold.

  Checked claims: none. The conditions name no fixed address of a
  caller's object. The script code can have any contents, and its length
  is bounded only by the largest storage request.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)

/-- The stack bytes that the helper and its callees write: 64 KiB below
the stack pointer and the frame above it. -/
def helperRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 65536, 65776)

/-- The entry state `u` of the helper and its memory. The number `k` counts
the storage requests that may follow. -/
structure HelperRequest (p : Permissions) (H : Heap (Data p)) (u : State) (k : Nat)
    (E : HelperCall) (ptrSig ptrKey start table target : Word) (sig key code : List UInt8) :
    Prop where
  /-- The function entry. -/
  pc : u.pc = helperEntry
  /-- The stack pointer of the caller. -/
  top : u.regs 2 = E.sp + 240#64
  /-- It has the alignment of the calling convention. -/
  aligned : E.sp.toNat % 16 = 0
  /-- The registers of the caller. -/
  kept : ∀ j ∈ saved, u.regs j = E.g j
  /-- The return address. -/
  link : u.regs 1 = E.back
  /-- It is an instruction address. -/
  even : E.back.toNat % 2 = 0
  /-- The helper owns its part of the stack. -/
  stack : H.Owned u.mem (helperRange E.sp).1 (helperRange E.sp).2
  /-- Later storage requests succeed. -/
  requests : H.room u.mem k
  /-- The signature operand. -/
  sigVec : Operand p H (helperRange E.sp) u.mem E.sig ptrSig sig
  /-- Its register. -/
  sigArg : u.regs 10 = E.sig
  /-- A script element has at most 520 bytes. -/
  sigSmall : sig.length ≤ 520
  /-- The key operand. -/
  keyVec : Operand p H (helperRange E.sp) u.mem E.key ptrKey key
  /-- Its register. -/
  keyArg : u.regs 11 = E.key
  /-- The start of the script code. -/
  first : u.regs 12 = start
  /-- Its end. -/
  last : u.regs 13 = start + word code.length
  /-- The largest storage request bounds the script. -/
  limit : slack code.length ≤ heapLimit
  /-- The script can be read. -/
  codeRead : Span p.readable start code.length
  /-- It is in use. -/
  codeOwn : H.Owned u.mem start code.length
  /-- It is not on the helper's stack. -/
  codeAway : Apart (helperRange E.sp) (start, code.length)
  /-- Its contents. -/
  codeData : ShaReply.argument u.mem start (word code.length) = code
  /-- The flags register. -/
  flagsArg : u.regs 15 = X86.Eval.Consensus.argument E.flags
  /-- An ECDSA signature version. -/
  ecdsa : E.version = .base ∨ E.version = .witnessV0
  /-- Its register. -/
  versionArg : u.regs 17 = versionWord E.version
  /-- The checker register. -/
  checkerArg : u.regs 16 = E.checker
  /-- The method table of the checker. -/
  method : readLE u.mem E.checker 8 = table
  /-- The table pointer can be read. -/
  methodRead : DataAccess p.readable E.checker 8
  /-- It is in use. -/
  methodOwn : H.Owned u.mem E.checker 8
  /-- It is not on the helper's stack. -/
  methodAway : Apart (helperRange E.sp) (E.checker, 8)
  /-- The first method. -/
  entry : readLE u.mem table 8 = target
  /-- The table entry can be read. -/
  entryRead : DataAccess p.readable table 8
  /-- It is in use. -/
  entryOwn : H.Owned u.mem table 8
  /-- It is not on the helper's stack. -/
  entryAway : Apart (helperRange E.sp) (table, 8)
  /-- The method is an instruction address. -/
  targetEven : target.toNat % 2 = 0
  /-- The status pointer lies above the frame. -/
  errArg : readLE u.mem (E.sp + 240#64) 8 = E.err
  /-- It can be read. -/
  errRead : DataAccess p.readable (E.sp + 240#64) 8
  /-- It is not null. -/
  errSome : E.err ≠ 0
  /-- The status can be written. -/
  errWrite : DataAccess p.writable E.err 4
  /-- It is in use. -/
  errOwn : H.Owned u.mem E.err 4
  /-- It is not on the helper's stack. -/
  errAway : Apart (helperRange E.sp) (E.err, 4)
  /-- It is not the stack guard. -/
  errGuard : Apart (E.err, 4) (E.cell, 8)
  /-- It is not the pointer to the guard. -/
  errSlot : Apart (E.err, 4) (guardSlot, 8)
  /-- The result pointer lies next to it. -/
  outArg : readLE u.mem (E.sp + 248#64) 8 = E.out
  /-- It can be read. -/
  outRead : DataAccess p.readable (E.sp + 248#64) 8
  /-- The result can be written. -/
  outWrite : DataAccess p.writable E.out 1
  /-- It is in use. -/
  outOwn : H.Owned u.mem E.out 1
  /-- It is not on the helper's stack. -/
  outAway : Apart (helperRange E.sp) (E.out, 1)
  /-- It is not the stack guard. -/
  outGuard : Apart (E.out, 1) (E.cell, 8)
  /-- It is not the pointer to the guard. -/
  outSlot : Apart (E.out, 1) (guardSlot, 8)
  /-- It is not the status. -/
  outErr : Apart (E.out, 1) (E.err, 4)

end BtcLean.Impl.ISA.RV64.CoreSpend
