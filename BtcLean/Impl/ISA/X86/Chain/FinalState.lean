import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.X86.Chain.BlockContextState

/-!
  # The loop over the lock times in btcd's checkBlockContext on x86-64

  The structure says what holds at the head of the loop. The frame has the height and the time
  for the lock times.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (DeploymentView Given epoch)
open Wide Go

/-- The loop looks at transaction `i` next. The list of the transactions is at `a`. -/
structure FinalState (G : Program) (S : Given) (D : DeploymentView) (old : List (Word × Nat))
    (c : SanityCall) (more : List (Word × Nat)) (e : Nat) (a : Word) (height time i : Nat) (q : Nat
        → Word)
    (heap : Memory) : Prop where
  /-- The state of the function. -/
  st : BlockContextState G S D old c more e q heap
  /-- The list. -/
  list : readLE heap (c.u 4 + 18446744073709551528#64) 8 = a
  /-- Its length. -/
  len : readLE heap (c.u 4 + 18446744073709551496#64) 8 = BitVec.ofNat 64 c.txs.length
  /-- The height. -/
  level : readLE heap (c.u 4 + 18446744073709551464#64) 4 = BitVec.ofNat 64 height
  /-- The time has no nanoseconds. -/
  wall : readLE heap (c.u 4 + 18446744073709551472#64) 8 = 0#64
  /-- The seconds. -/
  seconds : readLE heap (c.u 4 + 18446744073709551480#64) 8 = BitVec.ofNat 64 (time + epoch)
  /-- RAX has the list. -/
  at0 : q 0 = a
  /-- RCX has the height. -/
  at1 : q 1 = BitVec.ofNat 64 height
  /-- RDX counts the transactions. -/
  at2 : q 2 = BitVec.ofNat 64 i
  /-- RBX has the length. -/
  at3 : q 3 = BitVec.ofNat 64 c.txs.length

end BtcLean.Impl.ISA.X86.Chain
