import BtcLean.Impl.ISA.X86.Retry
import BtcLean.Impl.ISA.Refill

/-!
  # Preserving the x86-64 reservation frame

  The two groups of stores precede a call to the flush wrapper.
  The wrapper can clobber caller-saved registers while preserving
  the designated stack bytes.

  Checked claims:
  * The stores up to the flush call affect only the helper frame
    and the nested return slot.
  * Preserving the live stack suffices for every reload and all
    the original caller saves used by the retry.
-/

namespace BtcLean.Impl.ISA.X86.Barrier

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 Apart DisjointRead readLE_store64)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.Barrier (frameWord)

variable {r : Nat → Word} {p start : Word} {m out : Memory} {live : Word → Prop}

/-- The flush sees all fifteen saves and the return word pushed by CALL. -/
def pending (r : Nat → Word) (p start : Word) (m : Memory) : Memory :=
  store64 (spills (capacityRegs r p start) (saved r m)) (frame (r 4) - 8)
    (btcdAMD64GCWriteBarrierBase + 141)

/-- The nested call's return word names the first register reload. -/
theorem pendingLink (r : Nat → Word) (p start : Word) (m : Memory) :
    readLE (pending r p start m) (frame (r 4) - 8) 8 = btcdAMD64GCWriteBarrierBase + 141 :=
  readLE_store64 ..

private theorem extra (r : Nat → Word) (p start : Word) (m : Memory) :
    Framed (saved r m) (spills (capacityRegs r p start) (saved r m)) (frame (r 4)) 96 := by
  have h := Spill.framed (frame (r 4)) 0 (saved r m) (words (capacityRegs r p start))
  rw [show frame (r 4) + BtcLean.Impl.ISA.Tokenizer.word 0 = frame (r 4) from
    BitVec.add_zero _] at h
  exact h

/-- The caller's saves and the nested return word are disjoint. -/
theorem separateLink (sp : Word) : Apart (sp - 8) sp 128 := by
  have h := DisjointRead.atOffsets sp (dst := -8) (src := 0)
    (width := 8) (count := 128) (by decide)
  rw [show sp + 0 = sp from BitVec.add_zero _, ← BitVec.sub_eq_add_neg] at h
  exact h

/-- A read disjoint from the whole stack also misses the initial 120 bytes. -/
theorem aboveLink {sp a : Word} {n : Nat} (h : DisjointRead (sp - 8) 128 a n) :
    DisjointRead sp 120 a n := by
  have hs := h.storeField 8 120 (by decide)
  rwa [show sp - 8 + BitVec.ofNat 64 8 = sp from BitVec.sub_add_cancel _ _] at hs

/-- The two groups of stores and the nested CALL affect only 128 bytes. -/
theorem pendingFrame (r : Nat → Word) (p start : Word) (m : Memory) :
    Framed m (pending r p start m) (frame (r 4) - 8) 128 := by
  intro a n safe
  have orig := aboveLink safe
  have push : Apart (frame (r 4) - 8) a n :=
    fun j hj => le_trans (by decide : 8 ≤ 128) (safe j hj)
  have small : DisjointRead (frame (r 4)) 96 a n :=
    fun j hj => le_trans (by decide : 96 ≤ 120) (orig j hj)
  exact (push.read_store _ _).trans ((extra r p start m a n small).trans (framed r m a n orig))

/-- Preserving the 120-byte local frame and original return address
keeps all twelve slow-path spills and the three initial saves. -/
theorem pendingSlots (stack : Span live (frame (r 4)) 128)
    (keep : Keeps live (pending r p start m) out) :
    Intact (capacityRegs r p start) (saved r m) out ∧ Slots r (readLE m (r 4) 8) out := by
  let sp := frame (r 4)
  have read (off : Word) (fit : off.toNat + 8 ≤ 128) :
      readLE out (sp + off) 8 =
        readLE (spills (capacityRegs r p start) (saved r m)) (sp + off) 8 := by
    have sep := (separateLink sp).field off.toNat 8 fit
    rw [show BitVec.ofNat 64 off.toNat = off by simp] at sep
    exact (frameWord keep stack off fit).trans (sep.read_store _ _)
  constructor
  · intro off hi aligned
    exact read off (by omega)
  have same (off : Word) (lo : 96 ≤ off.toNat) (fit : off.toNat + 8 ≤ 128) :
      readLE out (sp + off) 8 = readLE (saved r m) (sp + off) 8 := by
    apply (read off fit).trans
    apply extra
    intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨r12, r13, bp, link⟩ := savedSlots r m
  have caller := same 120 (by decide) (by decide)
  rw [show sp + 120 = r 4 from BitVec.sub_add_cancel _ _] at caller
  exact ⟨(same 96 (by decide) (by decide)).trans r12,
    (same 104 (by decide) (by decide)).trans r13,
    (same 112 (by decide) (by decide)).trans bp, caller.trans link⟩

end BtcLean.Impl.ISA.X86.Barrier
