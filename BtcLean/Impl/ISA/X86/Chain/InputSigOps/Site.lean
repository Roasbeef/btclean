import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The arguments of Core's witness count for an input on x86-64

`CountWitnessSigOps(const CScript& scriptSig, const CScript& scriptPubKey, const
CScriptWitness* witness, unsigned int flags)` gets the script of the input at
RDI, the script of the spent output at RSI, the witness at RDX and the flags in
ECX. The compiler has put the first test of the guard of the empty witness into
the function, so a guard of 1 is all that the proof needs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given HeldScript ScriptAt StackAt flagArgument inputCost)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The guard of the empty witness that replaces a missing one. -/
abbrev emptyWitnessGuard : Word := 16580168#64

/-- A call of the function. It uses 4392 bytes of stack. -/
structure InputSite (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word)
    (flags : Script.Flags) (sig lock : List UInt8) (s : Word) (witness : List (List UInt8))
    (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 4392#64) 4400
  /-- The script of the input. -/
  sigAt : ScriptAt (user p) (r 7) sig m
  /-- It is not too long. -/
  sigSmall : sig.length ≤ largeLimit
  /-- The script of the spent output. -/
  lockAt : HeldScript (user p) H (r 6) lock s m
  /-- The stack is apart from the object of that script. -/
  offLock : Apart (r 4 - 4392#64, 4400) (r 6, 32)
  /-- The stack is apart from its bytes. -/
  offText : Apart (r 4 - 4392#64, 4400) (s, lock.length)
  /-- The witness. -/
  items : StackAt (user p) (r 2) witness m
  /-- Its last item is not too long. -/
  itemSmall : (witness.getLast?.getD []).length ≤ largeLimit
  /-- The flags. -/
  mask : (r 1).setWidth 32 = (flagArgument flags).setWidth 32
  /-- Core asserts that the witness rules come with the script hash rules. -/
  both : flags.witness = true → flags.p2sh = true
  /-- The guard of the empty witness can be read, and nothing writes it again. -/
  given : Given (user p) 1 (emptyWitnessGuard, 1)
  /-- The empty witness has its value. -/
  built : readLE m emptyWitnessGuard 1 = 1#64
  /-- There is room for the scripts that the function builds. -/
  room : ∃ k, H.room m (k + inputCost lock sig witness)

end BtcLean.Impl.ISA.X86.Chain
