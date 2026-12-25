import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.X86.SchnorrHashOpening

/-!
  # A call of x86-64 SignatureHashSchnorr

  The caller passes the transaction, its precomputed hashes, the
  execution data and the result buffer. The signature version selects
  key path or tapscript.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core.Bip341
open Core.Sha (Buffered)
open Hasher

/-- A call for the input `i` of the transaction `body` that spends `out`.
The return link is at `sp + 424`. -/
structure Request (p : Permissions) (sp : Word) (s : State)
    (dst exec tx row cache coin data : Word) (i : Nat) (body : TxBody) (input : TxIn)
    (outs : List TxOut) (out : TxOut) (kind : UInt8) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 424#64
  /-- The code is mapped and the stack block may be used. -/
  env : Env routine p sp s.mem
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The frame, the link and the two stack arguments are readable. -/
  stack : UserSpan p.readable sp 444
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 424#64) 8).toNat < 2 ^ 47
  /-- The thread's stack guard is a caller range. -/
  guard : Foreign routine p sp (s.fsBase + 40#64) 8
  /-- RDI is the result pointer. -/
  destArg : s.regs 7 = dst
  /-- RSI is the execution data. -/
  execArg : s.regs 6 = exec
  /-- RDX is the transaction. -/
  txArg : s.regs 2 = tx
  /-- ECX is the input index. -/
  indexArg : (s.regs 1).truncate 32 = BitVec.ofNat 32 i
  /-- The low byte of R8 is the hash type. -/
  typeArg : (s.regs 8).truncate 8 = kind.toBitVec
  /-- R9D is TAPSCRIPT exactly when there is an extension and TAPROOT
  otherwise. -/
  versionArg : (s.regs 9).truncate 32 = if ext.isSome then 3#32 else 2#32
  /-- The first stack argument is the precomputed data. -/
  cacheArg : readLE s.mem (sp + 432#64) 8 = cache
  /-- The transaction. -/
  operands : Operands (user p) routine.zone sp s.mem tx row i body input
  /-- The precomputed data covers this transaction. -/
  prepared : Prepared (user p) routine.zone sp s.mem cache coin data i body outs out
  /-- The execution data holds the annex and the extension. -/
  given : ExecData (user p) routine.zone sp s.mem exec i body annex ext
  /-- The global context is a caller range. -/
  tagArea : Foreign routine p sp tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem tagged (tagPrefix "TapSighash")
  /-- The result buffer is writable. -/
  write : UserSpan p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign routine p sp dst 32
  /-- The output cache is writable. -/
  cacheWrite : UserSpan p.writable (exec + 88#64) 33
  /-- The result buffer overlaps none of the guard, the return link and
  the execution data. -/
  apart : DisjointRead dst 32 (s.fsBase + 40#64) 8 ∧ DisjointRead dst 32 (sp + 424#64) 8 ∧
    DisjointRead dst 32 exec 121
  /-- The hash in the output cache overlaps neither the guard nor the
  return link. -/
  hashApart : DisjointRead (exec + 88#64) 32 (s.fsBase + 40#64) 8 ∧
    DisjointRead (exec + 88#64) 32 (sp + 424#64) 8
  /-- The same holds for the flag of the output cache. -/
  flagApart : DisjointRead (exec + 120#64) 1 (s.fsBase + 40#64) 8 ∧
    DisjointRead (exec + 120#64) 1 (sp + 424#64) 8

end BtcLean.Impl.ISA.X86.SchnorrHash
