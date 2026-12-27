import BtcLean.Impl.ISA.HandlerStage
import BtcLean.Impl.ISA.RV64.LoopPush
import BtcLean.Impl.ISA.RV64.MethodErrorNeeds
import BtcLean.Impl.ISA.RV64.ParseWrongFrame
import BtcLean.Impl.ISA.RV64.SavedStackSet
import BtcLean.Impl.ISA.RV64.ScriptHashReplace

/-!
  # The memory around setStack on RV64

  setStack and its callees use 304 bytes below the stack pointer and three
  argument slots of the caller.

  Checked claims:
  * The stack record lies outside these frames, the array and the inputs lie
    outside both.
  * A routine that keeps every byte outside these places costs the caller
    nothing.
-/

namespace BtcLean.Impl.ISA.RV64.SavedStack

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Handler (Ground Stage spots)
open BtcLean.Impl.ISA.RV64.Loop (BarrierOff)
open BtcLean.Impl.ISA.RV64.Method (ErrorNeeds)
open BtcLean.Impl.ISA.RV64.ScriptHash (belowFrame word_bytes)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The code of setStack. -/
structure RefillCode (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) : Prop where
  /-- setStack. -/
  set : Linked p I m (btcdRV64SetStackBase, btcdRV64SetStack)
  /-- DropN. -/
  drop : Linked p I m (btcdRV64DropNBase, btcdRV64DropN)
  /-- nipN. -/
  nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN)
  /-- DropN can return an error. -/
  errors : ErrorNeeds p lib H I m
  /-- The write barrier is off. -/
  barrier : BarrierOff p I m

variable {G : Ground} {a : StackArea} {m heap : Memory} {b : Word} {k n : Nat}

/-- The record of the main stack lies outside the frames. -/
theorem record_off (h : Stage G a m) : Span a.Off (G.vm + 288) 24 := by
  refine ⟨(h.read.field 288 24 (by decide)).1, fun i lt => ?_⟩
  by_cases one : i < 8
  · exact h.frame.off _ (h.fixed.1.2 i one)
  by_cases two : i < 16
  · have := h.depth.off.2 (i - 8) (by omega)
    rwa [show G.vm + 296 + BitVec.ofNat 64 (i - 8) = G.vm + 288 + BitVec.ofNat 64 i by
      rw [show (296 : Word) = 288 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc,
        BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]] at this
  have := h.frame.off _ (h.fixed.2.2 (i - 16) (by omega))
  rwa [show G.vm + 304 + BitVec.ofNat 64 (i - 16) = G.vm + 288 + BitVec.ofNat 64 i by
    rw [show (304 : Word) = 288 + BitVec.ofNat 64 16 from rfl, ← BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]] at this

/-- The record does not overlap the rows. -/
theorem record_apart (h : Stage G a m) : DisjointRead G.main (24 * G.rows) (G.vm + 288) 24 := by
  have one : DisjointRead G.main (24 * G.rows) (G.vm + 288) 8 := fun i lt =>
    h.rows.apart _ (h.fixed.1.2 i lt)
  have three : DisjointRead G.main (24 * G.rows) (G.vm + 304) 8 := fun i lt =>
    h.rows.apart _ (h.fixed.2.2 i (by omega))
  refine (one.join (l := 16) ?_ : DisjointRead _ _ _ (8 + 16))
  rw [show G.vm + 288 + word 8 = G.vm + 296 from BitVec.add_assoc _ _ _]
  refine (h.apart.flip.join (l := 8) ?_ : DisjointRead _ _ _ (8 + 8))
  rwa [show G.vm + 296 + word 8 = G.vm + 304 from BitVec.add_assoc _ _ _]

/-- A routine below the frame that keeps all other bytes and the saved link is
free for the caller. -/
theorem refilled_spent (h : Stage G a m) (deep : 304 ≤ a.depth) (slots : 32 ≤ a.top)
    (kept : ∀ x, DisjointRead (a.sp - word 304) 336 x 1 → DisjointRead (G.vm + 296) 8 x 1 →
      DisjointRead G.main (24 * G.rows) x 1 → readLE heap x 1 = readLE m x 1)
    (link : readLE heap a.sp 8 = readLE m a.sp 8) :
    GoSpent G.H a.sp (spots G.vm G.main G.rows (a.sp + word 8) 24) 0 m heap := by
  have low := h.frame.held.deep
  have whole := (h.frame.held.base h.frame.held.read).1
  have at_ {b x : Word} {k : Nat} (away : k ≤ (x - b).toNat) : DisjointRead b k x 1 := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using away
  refine .plain (fun x mine => ?_) fun x safe out => ?_
  · exact byte_same (kept x (at_ (h.frame.held.off_low (h.frame.held.records x mine) deep
      (by omega))) (at_ (h.depth.records mine)) (at_ (h.rows.records mine)))
  have args := out _ (.head _)
  have place := x.isLt
  have bound := a.sp.isLt
  dsimp only at args
  by_cases own : (x - a.sp).toNat < 8
  · have same := word_bytes link _ own
    rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel] at same
  refine byte_same (kept x (at_ ?_) (at_ (out _ (.tail _ (.head _))))
    (at_ (out _ (.tail _ (.tail _ (.head _))))))
  rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat] at args
  rw [BitVec.toNat_sub] at own
  rw [BitVec.toNat_sub, StackArea.below_nat (by omega)]
  rcases safe.high with under | over <;> omega

end BtcLean.Impl.ISA.RV64.SavedStack
