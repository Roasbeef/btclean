import BtcLean.Impl.ISA.Spend.Entry
import BtcLean.Impl.ISA.Core.Heap

/-!
  # The witness length read by the btcd constructor

  NewEngine reloads the selected input after constructing both
  stacks. The input pointer slice and the selected length have to
  survive the intervening allocations. Checking for an unexpected
  witness does not require reading any of its payload bytes.

  Checked claims:
  * The transaction size, input array, selected slot and witness
    length still describe the original input after a prefix that
    preserves live reads outside the constructor frame.
  * A represented positive witness length is nonzero as a Go word.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {permit : Word → Nat → Prop} {m heap : Memory} {sp tx idx : Word}
  {i count len n : Nat} {live : Word → Prop}

/-- The constructor can follow the original input pointer again and
read the length of the witness slice from that same input. -/
structure Entry.WitnessFields (e : Entry permit m sp tx idx i count len)
    (live : Word → Prop) (n : Nat) : Prop where
  /-- The witness slice length is readable outside the frame. -/
  length : Field permit m sp (e.input + 72) (word n)
  /-- The length fits a nonnegative Go int. -/
  fits : n < 2 ^ 63
  /-- The input count survives allocation. -/
  sizeLive : Span live (tx + 16) 8
  /-- The input array pointer survives allocation. -/
  dataLive : Span live (tx + 8) 8
  /-- The selected input pointer survives allocation. -/
  slotLive : Span live (e.slots + (idx <<< 3)) 8
  /-- The witness length survives allocation. -/
  lengthLive : Span live (e.input + 72) 8

variable {e : Entry permit m sp tx idx i count len}

/-- The four live loads recover the same selected input and its
witness length after a prefix that preserves those reads. -/
theorem Entry.WitnessFields.after (h : e.WitnessFields live n)
    (kept : Preserved live sp 296 m heap) :
    readLE heap (tx + 16) 8 = word count ∧ readLE heap (tx + 8) 8 = e.slots ∧
    readLE heap (e.slots + (idx <<< 3)) 8 = e.input ∧
    readLE heap (e.input + 72) 8 = word n :=
  ⟨(kept _ _ h.sizeLive e.size.2.1).trans e.size.2.2,
   (kept _ _ h.dataLive e.data.2.1).trans e.data.2.2,
   (kept _ _ h.slotLive e.slot.2.1).trans e.slot.2.2,
   (kept _ _ h.lengthLive h.length.2.1).trans h.length.2.2⟩

/-- A nonempty represented witness has nonzero machine length. -/
theorem Entry.WitnessFields.nonzero (h : e.WitnessFields live n) (pos : 0 < n) :
    word n ≠ 0 := by
  intro zero
  have val := congrArg BitVec.toInt zero
  rw [Tokenizer.word_signed h.fits, show (0 : Word).toInt = 0 from rfl] at val
  omega

end BtcLean.Impl.ISA.Spend
