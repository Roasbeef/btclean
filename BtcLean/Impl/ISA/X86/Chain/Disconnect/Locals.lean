import BtcLean.Impl.ISA.X86.Chain.Disconnect.Ground

/-!
# The frame of `DisconnectBlock`

Checked claims:

* `Locals.copied`: the words of the frame that the loops keep survive a step that leaves them
  alone.
* `Locals.kept`: it is enough that the step leaves these words alone.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {r : Nat → Word} {v fs block index : Word} {m₀ m heap : Memory}

/-- The words of the frame of `DisconnectBlock` that its loops keep: the pointers to the
undo data, the block, its index and the view, the canary, the saved registers and the return
address. -/
structure Locals (r : Nat → Word) (fs block index v : Word) (m₀ m : Memory) : Prop where
  /-- The address of the undo data. -/
  undo : readLE m (r 4 - 456#64) 8 = r 4 - 392#64
  /-- The block. -/
  block : readLE m (r 4 - 440#64) 8 = block
  /-- The block index. -/
  index : readLE m (r 4 - 432#64) 8 = index
  /-- The view. -/
  view : readLE m (r 4 - 408#64) 8 = v
  /-- The canary. -/
  canary : readLE m (r 4 - 64#64) 8 = readLE m₀ (fs + 40#64) 8
  /-- The saved registers. -/
  saved : readLE m (r 4 - 48#64) 8 = r 3 ∧ readLE m (r 4 - 40#64) 8 = r 12 ∧
    readLE m (r 4 - 32#64) 8 = r 13 ∧ readLE m (r 4 - 24#64) 8 = r 14 ∧
    readLE m (r 4 - 16#64) 8 = r 15 ∧ readLE m (r 4 - 8#64) 8 = r 5
  /-- The return address. -/
  link : readLE m (r 4) 8 = readLE m₀ (r 4) 8

/-- The words of the frame survive a step that leaves them alone. -/
theorem Locals.copied (h : Locals r fs block index v m₀ m)
    (low : Copy m heap (r 4 - 456#64) (r 4 - 456#64) 56)
    (high : Copy m heap (r 4 - 64#64) (r 4 - 64#64) 72) : Locals r fs block index v m₀ heap := by
  obtain ⟨undo, blockAt, indexAt, view, canary, ⟨s3, s12, s13, s14, s15, s5⟩, link⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact⟩

/-- The words survive a step that writes only the counters of the loops between them. -/
theorem Locals.kept (h : Locals r fs block index v m₀ m)
    (undo : Copy m heap (r 4 - 456#64) (r 4 - 456#64) 8)
    (pointers : Copy m heap (r 4 - 440#64) (r 4 - 440#64) 16)
    (view : Copy m heap (r 4 - 408#64) (r 4 - 408#64) 8)
    (high : Copy m heap (r 4 - 64#64) (r 4 - 64#64) 72) : Locals r fs block index v m₀ heap := by
  obtain ⟨was, blockAt, indexAt, viewAt, canary, ⟨s3, s12, s13, s14, s15, s5⟩, link⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩, by rv_fact⟩

end BtcLean.Impl.ISA.X86.Chain
