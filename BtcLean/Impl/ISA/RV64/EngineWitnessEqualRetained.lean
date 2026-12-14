import BtcLean.Impl.ISA.RV64.EngineWitnessEqualStore

/-!
  # Preserved RV64 caller memory after pushing the comparison bit

  Checked claims:
  * The push updates only the header at index two and the depth.
  * Its result byte, the two earlier slots and the wrapper's
    link, engine and opcode pointer survive.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


/-- The depth and new slot are the only changes after +144. -/
theorem EqualStored.read (stored : EqualStored s t out)
    (depth : DisjointRead (window 0 + 296) 8 x n)
    (slot : DisjointRead (StackPush.slot (window 2) 2) 24 x n) :
    readLE out.mem x n = readLE t.mem x n := by
  rw [stored.2.2.2.2.2.2, StackPush.read depth slot]

/-- The result byte remains one after the equality return. -/
theorem EqualStored.one (stored : EqualStored s t out) (ready : ReadyEqual s t)
    (yes : s.regs 10 = 1) : out.mem (window 6) = 1 := by
  have byte := stored.read (x := window 6) (n := 1)
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  rw [readByte, readByte, ready.one yes] at byte
  simpa using congrArg (BitVec.truncate 8) byte

/-- Both allocation branches and the result stores retain caller
data outside the original frame. -/
theorem EqualStored.kept (stored : EqualStored s t out) (ready : ReadyEqual s t) :
    Core.Heap.Preserved live old 296 s.mem out.mem := by
  apply ready.kept.trans
  intro a n held _
  exact stored.read
    (((equalWindow 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))
    (((equalWindow 2 (by decide) 72 (by decide)).apart held).storeField 48 24 (by decide))

/-- The argument words used by OP_EQUALVERIFY, its link and the
outer caller's saved return word are still in their original slots. -/
theorem EqualStored.links (stored : EqualStored s t out) (ready : ReadyEqual s t)
    (seen : Compared h key v s) :
    readLE out.mem (verifySP + 56) 8 = record btcdRV64OpcodesBase 136 ∧
    readLE out.mem (verifySP + 88) 8 = window 0 ∧
    readLE out.mem verifySP 8 = btcdRV64DispatchOpcodeBase + 1632 ∧
    readLE out.mem (dispatchBase old) 8 = readLE v.mem (dispatchBase old) 8 := by
  obtain ⟨_, _, opcode, vm, ra, next⟩ := seen.saved
  refine ⟨Eq.trans ?_ opcode, Eq.trans ?_ vm, Eq.trans ?_ ra, Eq.trans ?_ next⟩
  all_goals refine (stored.read ?_ ?_).trans (ready.frame _ _ ?_)
  all_goals apply separate <;> decide

/-- The two unlocking headers lie strictly below the pushed result. -/
theorem EqualStored.slots (stored : EqualStored s t out) (ready : ReadyEqual s t)
    (seen : Compared h key v s) : PriorSlots (window 2) 2 v.mem out.mem := by
  have engine : DisjointRead (window 0 + 296) 8 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have scratch : DisjointRead nipSP 352 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have fresh : DisjointRead (window 6) 1 (window 2) 48 :=
    separate (by decide) (by decide) (by decide)
  have earlier := StackPush.previous (window 2) (show 2 < 1003 by decide) (by decide)
  intro j hj off fit
  have within {z : Word} {n : Nat} (safe : DisjointRead z n (window 2) 48) :
      DisjointRead z n (StackPush.slot (window 2) j + off) 8 := by
    simpa [StackPush.slot, word] using
      (safe.field (24 * j) 24 (by omega)).field off.toNat 8 fit
  exact (stored.read (within engine) (within earlier)).trans
    ((ready.frame _ _ (within fresh)).trans (seen.read (within scratch) (within engine)))


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
