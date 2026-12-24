import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseStack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashTrueCopy

/-!
  # The one-byte CHECKSIG result in the first RV64 slot

  After consuming the signature and key, the active stack has one
  header pointing at one live byte. The stack array keeps its original
  capacity. The temporary length never aliases a saved caller word.

  Checked claims:
  * The published header points to exactly one byte with value one.
  * Reads outside the four changed regions and both caller frames are preserved.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (headers payload reader)
open BtcLean.Impl.ISA.TokenizerImages
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open VerifyWitness (sp)
open Verify (child)
open Eval.Dup (LoopRegs)

variable {a b c d out x y z : State}

variable [room : StackRoom (BitVec 64)]

/-- The successful copy uses the prepared first header and writes
one byte to the allocation. -/
def trueSlot (m : Memory) : Memory := copiedBoolean (initializedSlot m true) true

/-- Memory after consuming both operands and publishing the result. -/
def trueStack (m : Memory) : Memory :=
  appendResult (trueSlot (emptyItems m (headers room.slots))) true

/-- Clearing the two vectors and publishing the single byte preserve
reads outside the header, its byte, the saved length and the end pointer. -/
theorem trueStack_read {a : Word} {n : Nat} (m : Memory)
    (slot : DisjointRead (headers room.slots) 24 a n)
    (scratch : DisjointRead (child sp + 120) 8 a n)
    (endAt : DisjointRead (sp + 64) 8 a n)
    (byte : DisjointRead (payload 2) 1 a n) :
    readLE (trueStack m) a n = readLE m a n := by
  unfold trueStack appendResult trueSlot copiedBoolean
  erw [endAt.read_store, (slot.storeField 8 8 (by decide)).read_store,
    ite_eq_left rfl, byte.read_store, initializedSlot_read _ _ slot scratch,
    emptyItems, endAt.read_store]

/-- The caller's saved frame and all its protected reads survive publication. -/
theorem trueStack_caller (m : Memory) : PreservesCaller m (trueStack m) := by
  intro a fit low stack
  apply trueStack_read
  all_goals first
    | exact callerAway fit low stack (by decide)
    | exact baseAway (by omega)

/-- The first stack slot describes exactly one allocated byte whose
value is one. Every other slot is spare. -/
theorem trueStack_header {last : Word}
    (stack : Core.Output.Header m (sp + 56) (headers room.slots) (headers room.slots + 48) last) :
    Core.Output.Header (trueStack m) (sp + 56) (headers room.slots) (headers room.slots + 24)
      last ∧
    Core.Output.Header (trueStack m) (headers room.slots) (payload 2) (payload 2 + 1)
      (payload 2 + 1) ∧
    readLE (trueStack m) (payload 2) 1 = 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (trueStack_read m (baseAway (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))).trans stack.1
  · exact readLE_store64 ..
  · exact (trueStack_read m (baseAway (by decide)) (away (by decide))
      (away (by decide)) (away (by decide))).trans stack.2.2
  have old := resultVector_header (clearResultSlot (emptyItems m (headers room.slots)) true) true
  unfold trueStack appendResult trueSlot copiedBoolean initializedSlot
  rw [ite_eq_left rfl]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · erw [DisjointRead.read_store (awayBase (by decide)),
      DisjointRead.read_store (afterBase (by decide)),
      DisjointRead.read_store (awayBase (by decide))]
    exact old.1
  · erw [DisjointRead.read_store (awaySlot (by decide)), readLE_store64]
    rfl
  · erw [DisjointRead.read_store (awaySlot (by decide)),
      DisjointRead.read_store (slotApart (by decide)),
      DisjointRead.read_store (awaySlot (by decide))]
    exact old.2.2
  erw [DisjointRead.read_store (away (by decide)), DisjointRead.read_store (slotAway (by decide))]
  simp [readLE, storeLE]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
