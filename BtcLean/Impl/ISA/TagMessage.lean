import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.ShaReply

/-!
  # The message of TaggedHash

  The Taproot code of btcd calls chainhash.TaggedHash for a list of one message.
  The list has one slice header with the address, the length and the capacity.
-/

namespace BtcLean.Impl.ISA.TagHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The only message in the list of slices at `list`. -/
def Message (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (list : Word)
    (input : List UInt8) : Prop :=
  Source p H a m list 24 ∧ readLE m (list + 8) 8 = word input.length ∧
    input.length ≤ (readLE m (list + 16) 8).toNat ∧
    Source p H a m (readLE m list 8) input.length ∧
    ShaReply.argument m (readLE m list 8) (word input.length) = input

end BtcLean.Impl.ISA.TagHash
