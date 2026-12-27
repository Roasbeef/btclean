import BtcLean.Impl.ISA.RV64.SegwitStores
import BtcLean.Impl.ISA.RV64.SigHashesTools

/-!
  # A buffer in the frame at the start and at the end of a loop on RV64

  calcHashPrevOuts and calcHashSequence clear their buffer before the loop.
  After the loop they read its header to find the message. They also store a
  number of four bytes one byte at a time.

  Checked claims:
  * The cleared buffer is empty.
  * The header words tell the address, the length and the capacity of the
    message.
  * Four stores of one byte are one store of four bytes.
-/

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {sp ptr cap : Word} {depth top bin : Nat}
  {I : Word → Prop} {start m : Memory} {msg : List UInt8}

/-- A buffer of zero words in the frame is empty. -/
theorem emptyBuffer {a : StackArea}
    (zero : ∀ i ∈ [0, 8, 16, 24], readLE m (a.sp + word (bin + i)) 8 = 0) :
    FrameBuffer p H a I start bin 0 0 [] m := by
  have at_ (i : Nat) : a.sp + word bin + word i = a.sp + word (bin + i) := by
    rw [BitVec.add_assoc]
    exact congrArg (a.sp + ·) (BitVec.ofNat_add _ _).symm
  have none {P : Word → Prop} : Span P 0 (0 : Word).toNat := ⟨by decide, fun _ hi => by cases hi⟩
  refine ⟨fun r mem => ?_, {
    base := zero 0 (by simp)
    size := (congrArg (readLE m · 8) (at_ 8)).trans (zero 8 (by simp))
    room := (congrArg (readLE m · 8) (at_ 16)).trans (zero 16 (by simp))
    unread := (congrArg (readLE m · 8) (at_ 24)).trans (zero 24 (by simp))
    fits := Nat.le_refl 0
    small := by decide
    bytes := rfl }⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨⟨none, none, none, none, fun _ _ => Nat.zero_le _⟩, fun _ hi => by cases hi⟩

/-- The header words of the buffer. -/
theorem headerWords (h : FrameBuffer p H ⟨sp, depth, top⟩ I start bin ptr cap msg m) :
    readLE m (sp + word (bin + 8)) 8 = word msg.length ∧ readLE m (sp + word (bin + 16)) 8 = cap ∧
      readLE m (sp + word (bin + 24)) 8 = 0 := by
  have at_ (i : Nat) : sp + word bin + word i = sp + word (bin + i) := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _).symm
  rw [← at_, ← at_, ← at_]
  exact ⟨h.2.size, h.2.room, h.2.unread⟩

/-- The message is a slice for a callee. -/
theorem message (h : FrameBuffer p H ⟨sp, depth, top⟩ I start bin ptr cap msg m) :
    Source p H ⟨sp, depth, top⟩ m ptr msg.length := by
  have fits := h.2.fits
  have cut {P : Word → Prop} (h : Span P ptr cap.toNat) : Span P ptr msg.length :=
    ⟨by have := h.1; omega, fun i hi => h.2 i (by omega)⟩
  exact ⟨cut h.data.read, cut h.data.safe, cut h.data.off⟩

/-- Four stores of one byte at an offset of the frame. -/
theorem spillAt (off : Nat) {x b0 b1 b2 b3 : Word} (h0 : b0.truncate 8 = x.truncate 8)
    (h1 : b1.truncate 8 = (x >>> 8).truncate 8) (h2 : b2.truncate 8 = (x >>> 16).truncate 8)
    (h3 : b3.truncate 8 = (x >>> 24).truncate 8) :
    storeLE 1 (storeLE 1 (storeLE 1 (storeLE 1 m (sp + word off) b0) (sp + word (off + 1)) b1)
      (sp + word (off + 2)) b2) (sp + word (off + 3)) b3 = storeLE 4 m (sp + word off) x := by
  have at_ (i : Nat) : sp + word (off + i) = sp + word off + word i := by
    rw [BitVec.add_assoc]
    exact congrArg (sp + ·) (BitVec.ofNat_add _ _)
  rw [at_ 1, at_ 2, at_ 3]
  exact Segwit.spill4 h0 h1 h2 h3

end BtcLean.Impl.ISA.RV64.SigHashes
