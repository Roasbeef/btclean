import BtcLean.Impl.ISA.HeapScriptAppend
import BtcLean.Impl.ISA.RV64.CoreDeleteFrame
import BtcLean.Impl.ISA.RV64.CoreDeleteLive
import BtcLean.Impl.ISA.RV64.CoreStorage
import BtcLean.Impl.ISA.RV64.CoreTransfer

/-!
  # The storage of FindAndDelete on RV64

  During the scan the frame holds the saved registers, two addresses and
  the iterator. The new script is an object in the frame.

  Checked claims:
  * Stores to other slots keep these words and the new script.
  * So do calls of the storage functions.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackBlock (spots)
open X86 (Slots Counts.value)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap start : Memory} {sp cell back data cur next : Word}
  {own mine news os rs : List (Word × Nat)} {k n c cap : Nat} {g : Nat → Word} {out : List UInt8}

/-- The facts between two steps, with the new script. -/
structure DeleteMemory (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (mine news : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp cell back cur data : Word)
    (cap : Nat) (out : List UInt8) (m : Memory) : Prop where
  /-- The frame and the storage. -/
  frame : DeleteFrame H S base start (scriptBlocks data cap ++ mine) news k g sp cell back cur m
  /-- The block of the new script was requested since the start. -/
  known : ∀ b ∈ scriptBlocks data cap, b ∈ news
  /-- The new script. -/
  object : HeapScript m (sp + 72#64) data cap out

/-- The block is not on the stack. -/
theorem DeleteMemory.away
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (some : 28 < cap) : Apart (data, cap) S :=
  h.frame.work.away _ (by simp [scriptBlocks_some some])

/-- The new script survives stores to other slots. -/
theorem DeleteMemory.move
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes (spots sp os) m heap) (loose : Loose os)
    (off : Beside os 72 32) (iter : readLE heap (sp + 64#64) 8 = next) :
    DeleteMemory H S base start mine news k g sp cell back next data cap out heap := by
  refine ⟨h.frame.move frame keep loose iter, h.known, ?_⟩
  have clear := StackBlock.clearSpot sp 72 32 off
  refine h.object.after keep clear ?_
  rcases h.object.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact fun r mem i lt => clear r mem i (by omega)
  · refine Clear.apart (r := (data, out.length)) fun r mem => ?_
    exact (((h.away some).mono (.head block.fits)).mono_right
      ((deleteSpots sp loose.1 r mem).trans frame.inside)).symm

/-- Stores to the other working slots keep the iterator as well. -/
theorem DeleteMemory.stores
    (h : DeleteMemory H S base start mine news k g sp cell back cur data cap out m)
    (frame : StackFrame S 4096 224 sp) (keep : Changes (spots sp os) m heap) (loose : Loose os)
    (off : Beside os 72 32) (off2 : Beside os 64 8) :
    DeleteMemory H S base start mine news k g sp cell back cur data cap out heap :=
  h.move frame keep loose off ((keep.read (StackBlock.clearSpot sp 64 8 off2)).trans h.frame.iter)

/-- The fields of the object are stored once the block has the bytes. -/
theorem DeleteFrame.publish {a : Word}
    (h : DeleteFrame H S base start ((a, c) :: mine) news k g sp cell back cur m)
    (known : (a, c) ∈ news) (frame : StackFrame S 4096 224 sp)
    (keep : Changes [(sp + 72#64, 32)] m heap)
    (bytes : ShaReply.argument m a (word out.length) = out) (le : out.length ≤ c)
    (some : 28 < c) (small : c < 2 ^ 31) (ptr : readLE heap (sp + 72#64) 8 = a)
    (room : readLE heap (sp + 80#64) 4 = word c)
    (size : readLE heap (sp + 100#64) 4 = word (out.length + 29)) :
    DeleteMemory H S base start mine news k g sp cell back cur a c out heap := by
  have blocks := scriptBlocks_some (data := a) some
  refine ⟨?_, by simp [blocks, known], .inr ⟨some, ?_, ptr, ?_, le, small⟩, ?_⟩
  · rw [blocks]
    exact h.touch frame keep fun r mem => .inl (List.mem_singleton.mp mem ▸ .refl)
  · rwa [BitVec.add_assoc]
  · rwa [BitVec.add_assoc]
  · refine (keep.argument ?_).trans bytes
    rw [Counts.value (by omega)]
    exact Clear.apart (r := (a, out.length)) fun r mem => List.mem_singleton.mp mem ▸
      (((h.work.away _ List.mem_cons_self).mono (.head le)).mono_right
        (frame.slot 72 32 (by decide))).symm

end BtcLean.Impl.ISA.RV64.CoreSpend
