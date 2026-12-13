import BtcLean.Impl.ISA.RV64.Retry
import BtcLean.Impl.ISA.Refill

/-!
  # Preserving the RV64 reservation frame

  The two groups of stores precede a call to the flush wrapper.
  The wrapper can clobber caller-saved registers while preserving
  the designated stack bytes.

  Checked claims:
  * The stores up to the flush call affect only the helper frame.
  * Preserving the live stack suffices for every reload and all
    the original caller saves used by the retry.
-/

namespace BtcLean.Impl.ISA.RV64.Barrier

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.WriteBarrier (frame saved readSaved savedWords)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.Barrier (frameWord)

variable {r : Nat → Word} {p start limit : Word} {m out : Memory} {live : Word → Prop}

/-- Memory at the flush entry includes all three initial saves and the
additional 23 words. -/
def pending (r : Nat → Word) (p start limit : Word) (m : Memory) : Memory :=
  spills (capacityRegs r p start limit) (saved r m)

private theorem extra (r : Nat → Word) (p start limit : Word) (m : Memory) :
    Framed (saved r m) (pending r p start limit m) (frame (r 2) + 8) 184 :=
  Spill.framed (frame (r 2)) 8 (saved r m) (words (capacityRegs r p start limit))

/-- Both groups of stores stay inside the 216-byte frame. -/
theorem pendingFrame (r : Nat → Word) (p start limit : Word) (m : Memory) :
    Framed m (pending r p start limit m) (frame (r 2)) 216 :=
  fun a n h => (extra r p start limit m a n (h.storeField 8 184 (by decide))).trans
    (readSaved h m)

/-- Keeping the 216-byte frame preserves all 23 slow-path spills and
also the link and argument words saved before the capacity test. -/
theorem pendingSlots (stack : Span live (frame (r 2)) 216)
    (keep : Keeps live (pending r p start limit m) out) :
    Intact (capacityRegs r p start limit) (saved r m) out ∧ Slots r (r 1) out := by
  constructor
  · intro off lo hi aligned
    exact frameWord keep stack off (by omega)
  let sp := frame (r 2)
  have words := extra r p start limit m
  obtain ⟨ra, a0, a1⟩ := savedWords r m
  have link := frameWord keep stack 0 (by decide)
  have prev := words (sp + 0) 8
    (DisjointRead.atOffsets sp (dst := 8) (src := 0) (by decide))
  rw [show sp + 0 = sp from BitVec.add_zero _] at link prev
  refine ⟨link.trans (prev.trans ra), ?_, ?_⟩
  · exact (frameWord keep stack 192 (by decide)).trans
      ((words _ _ (DisjointRead.atOffsets sp (dst := 8) (src := 192) (by decide))).trans a0)
  · exact (frameWord keep stack 200 (by decide)).trans
      ((words _ _ (DisjointRead.atOffsets sp (dst := 8) (src := 200) (by decide))).trans a1)

end BtcLean.Impl.ISA.RV64.Barrier
