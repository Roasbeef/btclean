import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.Core.Bip341.Modes
import BtcLean.Impl.ISA.Core.Bip341.Operands
import BtcLean.Impl.ISA.Core.Bip341.Prepared
import BtcLean.Impl.ISA.RV64.SchnorrHashStage

/-!
  # A call of RV64 SignatureHashSchnorr

  The caller passes the transaction, its precomputed hashes, the
  execution data and the result buffer. The signature version selects
  key path or tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core.Bip341
open Core.Sha (Buffered)
open Hasher

/-- The address of the global hash context for the TapSighash tag. -/
abbrev tagContext : Word := coreRV64HasherTapSighash

/-- A call for the input `i` of the transaction `body` that spends `out`.
The stack pointer at entry is `sp + 448`. -/
structure Request (p : Permissions) (sp cell : Word) (s : State)
    (dst exec tx row cache coin data : Word) (i : Nat) (body : TxBody) (input : TxIn)
    (outs : List TxOut) (out : TxOut) (kind : UInt8) (annex : Option (List UInt8))
    (ext : Option ScriptPathExtension) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 448#64
  /-- The code is mapped and the stack block may be used. -/
  env : Env routine p sp s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the result pointer. -/
  destArg : s.regs 10 = dst
  /-- A1 is the execution data. -/
  execArg : s.regs 11 = exec
  /-- A2 is the transaction. -/
  txArg : s.regs 12 = tx
  /-- The low half of A3 is the input index. -/
  indexArg : (s.regs 13).truncate 32 = BitVec.ofNat 32 i
  /-- A4 is the hash type. -/
  typeArg : s.regs 14 = wide kind
  /-- A5 is TAPSCRIPT exactly when there is an extension and TAPROOT
  otherwise. -/
  versionArg : s.regs 15 = if ext.isSome then 3 else 2
  /-- A6 is the precomputed data. -/
  cacheArg : s.regs 16 = cache
  /-- The transaction. -/
  operands : Operands p.readable routine.zone sp s.mem tx row i body input
  /-- The precomputed data covers this transaction. -/
  prepared : Prepared p.readable routine.zone sp s.mem cache coin data i body outs out
  /-- The execution data holds the annex and the extension. -/
  given : ExecData p.readable routine.zone sp s.mem exec i body annex ext
  /-- The global context is a caller range. -/
  tagArea : Foreign routine p sp tagContext 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem tagContext (tagPrefix "TapSighash")
  /-- The linked multiplier for the input count is a caller range. -/
  thirteen : Foreign routine p sp coreRV64InverseThirteenBase 8
  /-- It is the inverse of thirteen. -/
  inputInverse : readLE s.mem coreRV64InverseThirteenBase 8 = 5675921253449092805
  /-- The linked multiplier for the output count is a caller range. -/
  five : Foreign routine p sp coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  outputInverse : readLE s.mem coreRV64InverseFiveBase 8 = 14757395258967641293
  /-- The global offset table entry of the guard is a caller range. -/
  got : Foreign routine p sp 0xd04a98 8
  /-- The entry holds the guard's address. -/
  gotEntry : readLE s.mem 0xd04a98 8 = cell
  /-- The stack guard is a caller range. -/
  guard : Foreign routine p sp cell 8
  /-- It is aligned. -/
  round : cell.toNat % 8 = 0
  /-- The result buffer is writable. -/
  write : Span p.writable dst 32
  /-- It lies outside the stack block. -/
  dest : Foreign routine p sp dst 32
  /-- The output cache is writable. -/
  cacheWrite : Span p.writable (exec + 88#64) 33
  /-- The result buffer overlaps neither the guard nor the execution
  data. -/
  apart : DisjointRead dst 32 cell 8 ∧ DisjointRead dst 32 exec 121
  /-- The output cache does not overlap the guard. -/
  cacheApart : DisjointRead (exec + 88#64) 32 cell 8 ∧ DisjointRead (exec + 120#64) 1 cell 8

end BtcLean.Impl.ISA.RV64.SchnorrHash
