import BtcLean.Impl.ISA.X86.VerifyUnlockDerPair
import BtcLean.Impl.ISA.X86.EvalPubKeyShortFill

/-!
  # Recovering both x86-64 compact slots after the initialization service

  A short significant field uses the leading bytes left by the
  initializer. The reply may change its output and its private
  scratch. Both regions are separate from this 64-byte input.

  Checked claims:
  * Every initialization reply preserves the zero buffer, both
    original fields and all the padding needed for the two scans.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m : Memory} {x z : Nat}
  {y k b e w q s t : State} {deep : Bool}

/-- For either concrete slot the measured alignment operation starts
the loop at the expected position for every supported length. -/
theorem compactSlotAligned {n : Nat} (bound : 0 < n ∧ n ≤ 32) :
    SlotAligned derSP n ∧ SlotAligned (derSP + 32) n := by
  have all : ∀ i : Fin 33, 0 < i.val →
      SlotAligned derSP i.val ∧ SlotAligned (derSP + 32) i.val := by
    unfold SlotAligned
    decide +kernel
  exact all ⟨n, by omega⟩ bound.1

/-- The initialization service may change its scratch and result, but
the 64-byte input at the top of the DER stack remains all zero. -/
theorem CompactRequest.padding (h : CompactRequest w) (reply : CompactReply w q) :
    FieldAt q.mem derSP zero := by
  have input := h.1.source.2
  rw [h.2.2.2] at input
  have low : DisjointRead 0x27000 ((w.regs 4).toNat - 0x27000) derSP 64 := by
    rw [h.2.1]
    exact separate (by decide) (by decide) (by decide)
  have high : DisjointRead (w.regs 6) 64 derSP 64 := by
    rw [h.2.2.1]
    exact separate (by decide) (by decide) (by decide)
  intro i hi
  have fits : i + 1 ≤ 64 := hi
  have eq := reply.zeroes.frame _ _ (low.field i 1 fits) (high.field i 1 fits)
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  apply Eq.trans _ (input i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The shortened signature remains the common source for each
header and both initial payloads after the first compact reply. -/
theorem AtDerEntry.shortFields (entry : AtDerEntry signature y b e)
    (pair : ShortPair signature.dropLast left right x z)
    (frame : Scan.Framed e.mem m 0x27000 984) :
    ShortInput m (payload 4) left right x z := by
  have input := entry.data.2
  rw [entry.args.2.1] at input
  have gap : DisjointRead 0x27000 984 (payload 4) 130 :=
    separate (by decide) (by decide) (by decide)
  have fit := pair.fit
  have len := pair.length
  apply FieldAt.short _ pair
  exact fun j hj => (frame.byte gap (i := j) (by omega)).trans (input j hj)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
