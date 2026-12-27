import BtcLean.Impl.ISA.RV64.Chain.HeldScript
import BtcLean.Impl.ISA.RV64.Chain.Objects.ItemAt
import BtcLean.Impl.ISA.RV64.Chain.ScriptFlags
import BtcLean.Impl.ISA.RV64.Chain.StaticGuard

/-!
# The arguments of Core's witness count for an input

`CountWitnessSigOps(const CScript& scriptSig, const CScript& scriptPubKey, const
CScriptWitness* witness, unsigned int flags)` gets the script of the input at A0,
the script of the spent output at A1, the witness at A2 and the flags in A3.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

/-- The guard of the empty witness that replaces a missing one. -/
abbrev emptyWitnessGuard : Word := 13701520#64

/-- A bound for the bytes that the function requests from the allocator. -/
def inputCost (lock sig : List UInt8) (witness : List (List UInt8)) : Nat :=
  lock.length + 3 * sig.length + (witness.getLast?.getD []).length

/-- A call of the function. It uses 4416 bytes of stack. -/
structure InputSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (r : Nat → Word)
    (flags : Flags) (sig lock : List UInt8) (s : Word) (witness : List (List UInt8))
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4416#64, 4416)
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 4416#64) 4416
  /-- The script of the input. -/
  sigAt : ScriptAt p (r 10) sig m
  /-- It is not too long. -/
  sigSmall : sig.length ≤ largeLimit
  /-- The script of the spent output. -/
  lockAt : HeldScript p H (r 11) lock s m
  /-- The stack is apart from the object of that script. -/
  offLock : Apart (r 2 - 4416#64, 4416) (r 11, 32)
  /-- The stack is apart from its bytes. -/
  offText : Apart (r 2 - 4416#64, 4416) (s, lock.length)
  /-- The witness. -/
  items : StackAt p (r 12) witness m
  /-- Its last item is not too long. -/
  itemSmall : (witness.getLast?.getD []).length ≤ largeLimit
  /-- The flags. -/
  mask : r 13 = flagArgument flags
  /-- Core asserts that the witness rules come with the script hash rules. -/
  both : flags.witness = true → flags.p2sh = true
  /-- The empty witness has its value. -/
  built : Built p lib emptyWitnessGuard m
  /-- There is room for the scripts that the function builds. -/
  room : ∃ k, H.room m (k + inputCost lock sig witness)

end BtcLean.Impl.ISA.RV64.Chain
