import BtcLean.Impl.ISA.DigestEqual
import BtcLean.Impl.ISA.X86.EngineWitnessHashReady

/-!
  # The x86-64 btcd key-hash comparison operands

  Checked claims:
  * The fourth item has the exact 20-byte slice in the locking script.
  * The two top slices agree byte for byte exactly when the selected
    key hashes to that script's public key hash.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

variable {heap : Memory}

/-- The four stack items include the computed digest followed by
the 20-byte slice of the spending condition at locking offset three. -/
def HashOperands (heap : Memory) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashItems heap sig signature key ∧
    SliceAt heap (StackPush.slot (window 2) 3) 0x9003 20 22 ∧
    (∀ j (hj : j < h.length), heap (0x9003 + word j) = h[j].toBitVec) ∧
    ((∀ j : Nat, j < 20 → heap (window 4 + word j) = heap (0x9003 + word j)) ↔
      Hash160.hash160 key.data = h)

/-- The header and byte readbacks identify both operands independently
of any branch taken by EQUALVERIFY. -/
theorem HashItems.operands (items : HashItems heap sig signature key)
    (top : PushItem permissions heap (window 2) 0x9000
      (Script.payToPubKeyHashScript h).length 2 25 3 ⟨20, h⟩)
    (size : h.length = 20) :
    HashOperands heap sig h signature key := by
  have entry : SliceAt heap (StackPush.slot (window 2) 3) 0x9003 (word h.length) 22 :=
    top.header
  rw [size] at entry
  have read : ∀ j (hj : j < h.length), heap (0x9003 + word j) = h[j].toBitVec := top.contents
  exact ⟨items, entry, read, DigestEqual.agrees size items.digest read⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
