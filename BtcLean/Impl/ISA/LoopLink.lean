import BtcLean.Impl.ISA.FramePuts
import BtcLean.Impl.ISA.LoopGiven

/-!
  # The word below the argument slots

  The caller of an opcode function keeps its own link in the word at the stack
  pointer. No opcode function writes this word, so the caller finds its link
  again.

  Checked claims:
  * The word at the stack pointer survives every opcode function.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError)

/-- The link of the caller survives. -/
theorem After.link {j : Job} {v : Visit} {m heap : Memory} {out : Except ScriptError ExecState}
    {err : Word} (h : Given j v m) (done : After j v m out err heap) :
    readLE heap v.a.sp 8 = readLE m v.a.sp 8 := by
  have top := h.area.2
  have safe := h.frame.slot (off := 0) (k := 8) (by omega)
  have zero : v.a.sp + word 0 = v.a.sp := BitVec.add_zero _
  have place := h.frame.held.base h.frame.held.write
  rw [zero] at safe
  refine done.1.read safe fun r mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · have := Segwit.gap_disjoint (sp := v.a.sp) (b := 8) (k := 40) (n := 8) (c := 0) (by omega)
      (by decide) (by decide)
    rwa [zero] at this
  · intro i lt
    by_contra! inside
    have far := (h.holds.owned r mem).off.2 _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at far
    have near := h.frame.held.off_high far (off := i) (n := 1) (by omega)
    rw [word, BitVec.sub_self] at near
    exact absurd near (by decide)

end BtcLean.Impl.ISA.Loop
