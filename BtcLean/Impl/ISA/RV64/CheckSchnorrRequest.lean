import BtcLean.Impl.ISA.Core.SchnorrOperands
import BtcLean.Impl.ISA.RV64.CheckSchnorrClass
import BtcLean.Impl.ISA.RV64.CheckSchnorrTexts
import BtcLean.Impl.ISA.RV64.SchnorrHashRequest
import BtcLean.Impl.ISA.RV64.XOnlyGlobals

/-!
  # A call of RV64 CheckSchnorrSignature

  The caller passes the checker, the signature, the key, the signature
  version, the execution data and a pointer for the error.

  The virtual table names the function of the generic class or the one of the
  class with the signature cache.
-/

namespace BtcLean.Impl.ISA.RV64.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (CheckContext)
open BtcLean.Script.Sighash (ScriptPathExtension)
open Core.Bip341 (tagPrefix)
open BtcLean.Serialize
open Core (SchnorrPlaces SchnorrOperands)
open Core.Sha (Buffered)
open SchnorrHash (tagContext)
open StackBlock (Away Foreign)

/-- A call for the input that `ctx` verifies. The stack pointer at entry is
`sp + 208`. -/
structure Request (p : Permissions) (lib : Library) (sp cell : Word) (s : State)
    (P : SchnorrPlaces) (ctx : CheckContext) (input : TxIn) (out : TxOut)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- The caller's stack pointer. -/
  top : s.regs 2 = sp + 208#64
  /-- The code is mapped. -/
  texts : Texts p s.mem
  /-- The stack block may be used. -/
  stack : Stack p sp
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : XOnly.Globals p block sp cell s.mem
  /-- RA is an even return address. -/
  link : s.regs 1 &&& ~~~1 = s.regs 1
  /-- A0 is the checker. -/
  thisArg : s.regs 10 = P.this
  /-- A1 is the signature. -/
  sigArg : s.regs 11 = P.sig
  /-- A2 is its length. -/
  lenArg : s.regs 12 = P.len
  /-- A3 is the key. -/
  keyArg : s.regs 13 = P.key
  /-- A4 is the length of the key. -/
  keyLenArg : s.regs 14 = 32
  /-- A5 is TAPSCRIPT exactly when there is an extension and TAPROOT
  otherwise. -/
  versionArg : s.regs 15 = if ext.isSome then 3 else 2
  /-- A6 is the execution data. -/
  execArg : s.regs 16 = P.exec
  /-- A7 is the place for the error. -/
  errArg : s.regs 17 = P.err
  /-- The objects of the call. -/
  operands : SchnorrOperands p.readable block sp s.mem P ctx input out annex ext
  /-- The class of the checker. -/
  kind : Class p lib sp cell s.mem P ctx.cache
  /-- The global context for the tag is a caller range. -/
  tagArea : Foreign p.readable block sp tagContext 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem tagContext (tagPrefix "TapSighash")
  /-- The linked multiplier for the input count is a caller range. -/
  thirteen : Foreign p.readable block sp coreRV64InverseThirteenBase 8
  /-- It is the inverse of thirteen. -/
  inputInverse : readLE s.mem coreRV64InverseThirteenBase 8 = 5675921253449092805
  /-- The linked multiplier for the output count is a caller range. -/
  five : Foreign p.readable block sp coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  outputInverse : readLE s.mem coreRV64InverseFiveBase 8 = 14757395258967641293
  /-- The output cache is writable. -/
  cacheWrite : Span p.writable (P.exec + 88#64) 33
  /-- The ranges that a lookup may change are writable and lie outside the
  stack block. -/
  idle : ∀ r ∈ P.idle, Span p.writable r.1 r.2 ∧ Away block sp r.1 r.2
  /-- They miss the execution data. -/
  idleExec : Clear P.idle P.exec 121
  /-- The two caches overlap neither the guard nor the global offset table. -/
  cacheGuard : Clear P.spare cell 8 ∧ Clear P.spare 0xd04a98 8
  /-- They do not overlap the data for libsecp256k1. -/
  cacheContext : XOnly.Avoids P.spare
  /-- The place for the error is writable, outside the stack and apart from
  the guard and the execution data. -/
  errArea : P.err ≠ 0 → DataAccess p.writable P.err 4 ∧ Away block sp P.err 4 ∧
    DisjointRead P.err 4 cell 8 ∧ DisjointRead P.err 4 P.exec 121

end BtcLean.Impl.ISA.RV64.CheckSchnorr
