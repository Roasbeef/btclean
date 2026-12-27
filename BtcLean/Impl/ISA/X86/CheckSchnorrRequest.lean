import BtcLean.Impl.ISA.Core.SchnorrOperands
import BtcLean.Impl.ISA.X86.CheckSchnorrClass
import BtcLean.Impl.ISA.X86.SchnorrHashRequest
import BtcLean.Impl.ISA.X86.XOnlyGlobals

/-!
  # A call of x86-64 CheckSchnorrSignature

  The caller passes the checker, the signature, the key and the signature
  version in registers. The execution data and a pointer for the error are
  on the stack above the return link.

  The virtual table names the function of the generic class or the one of the
  class with the signature cache.
-/

namespace BtcLean.Impl.ISA.X86.CheckSchnorr

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (CheckContext)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize
open Core (SchnorrPlaces SchnorrOperands)
open Core.Bip341 (tagPrefix)
open Core.Sha (Buffered)
open Hasher (user)
open SchnorrHash (tagged)
open StackBlock (Away Foreign)

/-- A call for the input that `ctx` verifies. The return link is at
`sp + 152`. -/
structure Request (p : Permissions) (lib : Library) (sp : Word) (s : State)
    (P : SchnorrPlaces) (ctx : CheckContext) (input : TxIn) (out : TxOut)
    (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) : Prop where
  /-- Control is at the linked entry. -/
  pc : s.pc = here
  /-- RSP addresses the return link. -/
  top : s.regs 4 = sp + 152#64
  /-- The direction flag is clear. -/
  direction : s.directionFlag = false
  /-- The code is mapped. -/
  texts : Texts p s.mem
  /-- The stack block may be used. -/
  room : Room p sp
  /-- The code of libsecp256k1, its context and the stack guard. -/
  globals : XOnly.Globals p block sp s.fsBase s.mem
  /-- The return link is canonical. -/
  link : (readLE s.mem (sp + 152#64) 8).toNat < 2 ^ 47
  /-- RDI is the checker. -/
  thisArg : s.regs 7 = P.this
  /-- RSI is the signature. -/
  sigArg : s.regs 6 = P.sig
  /-- RDX is its length. -/
  lenArg : s.regs 2 = P.len
  /-- RCX is the key. -/
  keyArg : s.regs 1 = P.key
  /-- R8 is the length of the key. -/
  keyLenArg : s.regs 8 = 32
  /-- R9D is TAPSCRIPT exactly when there is an extension and TAPROOT
  otherwise. -/
  versionArg : (s.regs 9).truncate 32 = if ext.isSome then 3#32 else 2#32
  /-- The first stack argument is the execution data. -/
  execArg : readLE s.mem (sp + 160#64) 8 = P.exec
  /-- The second one is the place for the error. -/
  errArg : readLE s.mem (sp + 168#64) 8 = P.err
  /-- The objects of the call. -/
  operands : SchnorrOperands (user p) block sp s.mem P ctx input out annex ext
  /-- The class of the checker. -/
  kind : Class p lib sp (s.fsBase + 40#64) s.mem P ctx.cache
  /-- The global context for the tag is a caller range. -/
  tagArea : Foreign (user p) block sp tagged 104
  /-- It has absorbed the prefix of the tag. -/
  tag : Buffered s.mem tagged (tagPrefix "TapSighash")
  /-- The output cache is writable. -/
  cacheWrite : UserSpan p.writable (P.exec + 88#64) 33
  /-- The ranges that a lookup may change are writable and lie outside the
  stack block. -/
  idle : ∀ r ∈ P.idle, UserSpan p.writable r.1 r.2 ∧ Away block sp r.1 r.2
  /-- They miss the execution data. -/
  idleExec : Clear P.idle P.exec 121
  /-- The two caches do not overlap the guard. -/
  cacheGuard : Clear P.spare (s.fsBase + 40#64) 8
  /-- They do not overlap the data for libsecp256k1. -/
  cacheContext : XOnly.Avoids P.spare
  /-- The place for the error is writable, outside the stack and apart from
  the guard and the execution data. -/
  errArea : P.err ≠ 0 → UserSpan p.writable P.err 4 ∧ Away block sp P.err 4 ∧
    DisjointRead P.err 4 (s.fsBase + 40#64) 8 ∧ DisjointRead P.err 4 P.exec 121

end BtcLean.Impl.ISA.X86.CheckSchnorr
