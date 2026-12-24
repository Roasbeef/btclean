import BtcLean.Impl.ISA.X86.CheckSigBody
import BtcLean.Impl.ISA.X86.CheckSigFrame
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.HeapScriptMove

/-!
  # A call to x86-64 EvalChecksig

  The interpreter passes the two operands, the script code after the last
  OP_CODESEPARATOR, the flags, the checker, the signature version and two
  result pointers. This module states what the memory must hold.

  Checked claims:
  * The conditions name no fixed address of a caller's object.
  * The script code can have any contents. Its length is bounded only by
    the largest storage request.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion)

/-- The number of the signature version. -/
def versionWord (version : SigVersion) : Word := if version = .base then 0 else 1

/-- The entry state `u` of the helper and its memory. The number `k` counts
the storage requests that may follow. -/
structure Request (p : Permissions) (H : Heap (Data p)) (u : State) (k : Nat)
    (sp vecSig ptrSig vecKey ptrKey start checker table target err out : Word)
    (flags : Script.Flags) (version : SigVersion) (sig key code : List UInt8) : Prop where
  /-- The function entry. -/
  pc : u.pc = here
  /-- The stack pointer addresses the return link. -/
  top : u.regs 4 = sp + 184#64
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The return address is a user address. -/
  user : (readLE u.mem (sp + 184#64) 8).toNat < 2 ^ 47
  /-- The code is mapped. -/
  linked : Linked p u.mem
  /-- The stack has room for the helper and its callees. -/
  room : Room p sp
  /-- The helper owns that part of the stack. -/
  stack : H.Owned u.mem (stackRange sp).1 (stackRange sp).2
  /-- Later storage requests succeed. -/
  requests : H.room u.mem k
  /-- The return link belongs to the caller. -/
  link : H.Owned u.mem (sp + 184#64) 8
  /-- The stack guard can be read. -/
  tls : UserSpan p.readable (u.fsBase + 40#64) 8
  /-- It is in use. -/
  guard : H.Owned u.mem (u.fsBase + 40#64) 8
  /-- It is not on the helper's stack. -/
  guardAway : Apart (stackRange sp) (u.fsBase + 40#64, 8)
  /-- The signature operand. -/
  sigVec : Operand p H (stackRange sp) u.mem vecSig ptrSig sig
  /-- Its register. -/
  sigArg : u.regs 7 = vecSig
  /-- A script element has at most 520 bytes. -/
  sigSmall : sig.length ≤ 520
  /-- The key operand. -/
  keyVec : Operand p H (stackRange sp) u.mem vecKey ptrKey key
  /-- Its register. -/
  keyArg : u.regs 6 = vecKey
  /-- The start of the script code. -/
  first : u.regs 2 = start
  /-- Its end. -/
  last : u.regs 1 = start + word code.length
  /-- The largest storage request bounds the script. -/
  limit : slack code.length ≤ heapLimit
  /-- The script can be read. -/
  codeRead : UserSpan p.readable start code.length
  /-- It is in use. -/
  codeOwn : H.Owned u.mem start code.length
  /-- It is not on the helper's stack. -/
  codeAway : Apart (stackRange sp) (start, code.length)
  /-- Its contents. -/
  codeData : ShaReply.argument u.mem start (word code.length) = code
  /-- The flags register. -/
  flagsArg : ((u.regs 9).truncate 32).zeroExtend 64 = Eval.Consensus.argument flags
  /-- An ECDSA signature version. -/
  ecdsa : version = .base ∨ version = .witnessV0
  /-- Its stack argument. -/
  versionArg : readLE u.mem (sp + 200#64) 4 = versionWord version
  /-- The checker argument. -/
  checkerArg : readLE u.mem (sp + 192#64) 8 = checker
  /-- The method table of the checker. -/
  method : readLE u.mem checker 8 = table
  /-- The table pointer can be read. -/
  methodRead : UserSpan p.readable checker 8
  /-- It is in use. -/
  methodOwn : H.Owned u.mem checker 8
  /-- It is not on the helper's stack. -/
  methodAway : Apart (stackRange sp) (checker, 8)
  /-- The first method. -/
  entry : readLE u.mem table 8 = target
  /-- The table entry can be read. -/
  entryRead : UserSpan p.readable table 8
  /-- It is in use. -/
  entryOwn : H.Owned u.mem table 8
  /-- It is not on the helper's stack. -/
  entryAway : Apart (stackRange sp) (table, 8)
  /-- The method lies in user memory. -/
  targetUser : target.toNat < 2 ^ 47
  /-- The status pointer. -/
  errArg : readLE u.mem (sp + 208#64) 8 = err
  /-- It is not null. -/
  errSome : err ≠ 0
  /-- The status can be written. -/
  errWrite : UserSpan p.writable err 4
  /-- It is in use. -/
  errOwn : H.Owned u.mem err 4
  /-- It is not on the helper's stack. -/
  errAway : Apart (stackRange sp) (err, 4)
  /-- It is not the stack guard. -/
  errGuard : Apart (err, 4) (u.fsBase + 40#64, 8)
  /-- It is not the return link. -/
  errLink : Apart (err, 4) (sp + 184#64, 8)
  /-- The result pointer. -/
  outArg : readLE u.mem (sp + 216#64) 8 = out
  /-- The result can be written. -/
  outWrite : UserSpan p.writable out 1
  /-- It is in use. -/
  outOwn : H.Owned u.mem out 1
  /-- It is not on the helper's stack. -/
  outAway : Apart (stackRange sp) (out, 1)
  /-- It is not the stack guard. -/
  outGuard : Apart (out, 1) (u.fsBase + 40#64, 8)
  /-- It is not the return link. -/
  outLink : Apart (out, 1) (sp + 184#64, 8)
  /-- It is not the status. -/
  outErr : Apart (out, 1) (err, 4)

end BtcLean.Impl.ISA.X86.CheckSig
