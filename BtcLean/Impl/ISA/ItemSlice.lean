import BtcLean.Impl.ISA.MultisigItem
import BtcLean.Impl.ISA.ShaReply
import BtcLean.Impl.ISA.SliceReg

/-!
  # A stack item as a slice argument

  The Taproot verifier takes a key and a signature as Go slices in registers. In
  the script loop both are items of the main stack. The layout is the same on
  both architectures.

  Checked claims:
  * The three words of an item are such a slice, also for a larger set of inputs.
-/

namespace BtcLean.Impl.ISA.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The words of the item in registers. -/
theorem Item.At.slice {x : Item} {p : Permissions} {I J : Word → Prop} {m : Memory}
    (h : x.At p I m) (wide : ∀ y, I y → J y) :
    SliceReg (fun y => p.readable y ∧ J y) m x.ptr (word x.bytes.length) (word x.cap)
      x.bytes := by
  have size : (word x.cap).toNat = x.cap := by
    have := h.2.2.2.2
    rw [word, BitVec.toNat_ofNat]
    omega
  exact {
    size := rfl
    room := by rw [size]; exact h.2.2.2.1
    span := ⟨h.1.1, fun i lt => ⟨(h.1.2 i lt).1, wide _ (h.1.2 i lt).2⟩⟩
    bytes := ShaReply.reads rfl (by have := h.2.2.1; omega) h.2.1 }

end BtcLean.Impl.ISA.Multisig
