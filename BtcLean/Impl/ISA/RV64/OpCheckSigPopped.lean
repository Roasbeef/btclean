import BtcLean.Impl.ISA.RV64.OpCheckSigEntry
import BtcLean.Impl.ISA.RV64.OpCheckSigSlots
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigSave

/-!
  # The state of the RV64 CHECKSIG opcode after both pops

  The top item of the main stack is the public key. The item below it is the
  signature. The opcode calls nipN twice. It saves the key slice, the signature
  slice and its engine in its frame.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The state of the opcode after both pops, with `d` items left on the main
stack. The frame of nipN starts at `low`, and the frame of the opcode follows. -/
structure Popped (low : Word) (c : Call) (keyLen sigLen d : Nat) (m : Memory) (t : State) :
    Prop where
  /-- The registers. -/
  entry : Entry (low + 136) c sigLen t
  /-- The saved words of the frame. -/
  slots : Slots (low + 136) c keyLen sigLen t.mem
  /-- Outside the two frames and the argument slots, only the depth changed. -/
  kept : ∀ x : Word, 1240 ≤ (x - low).toNat →
    t.mem x = storeLE 8 m (c.vm + 296) (word d) x

end BtcLean.Impl.ISA.RV64.OpCheckSig
