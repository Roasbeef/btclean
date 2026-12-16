import BtcLean.Impl.ISA.X86.VerifyUnlockReadCommitment

/-!
  # The free x86-64 commitment slot

  Three items occupy an array with capacity four. The interpreter
  will use the spare slot. The live set includes the separate reader
  allocation, old items and caller except for two possible spills.

  Checked claims:
  * The script, active frame, images and four-slot array satisfy the
    checked in-place path before the allocator request.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

/-- While inserting the expected hash, retain its reader buffer
and all the earlier item allocations outside the two spill words. -/
abbrev pushLive (items : Items) : Word → Prop :=
  spareKept (inserting live (reader 20) 20 items) sp

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual commitment buffer is separate from the old array
and all of the payloads already represented on the stack. -/
theorem LiteralReady.space (h : LiteralReady hash array items loop ready)
    (size : hash.length = 20) :
    DataAllocation (occupied live array 4 items) permissions (reader 20) 20 := by
  obtain ⟨_, _, _, _, _, _, _, alloc, _⟩ := h.via.2.1
  change DataAllocation _ _ _ hash.length at alloc
  rw [size] at alloc
  exact alloc

/-- The stored depth and actual allocation support the spare-slot
branch without assuming the result of its comparison. -/
theorem LiteralReady.room (h : LiteralReady hash array items loop ready)
    (depth : items.length = 3) (size : hash.length = 20) :
    SpareInputs permissions (pushLive items) ready.mem 0 sp (sp + 1984#64)
      array (reader 20) 3 4 20 hash := by
  have hdr := h.frame
  obtain ⟨_, _, r, env⟩ := hdr.source.inputs (off := 23) (n := 2) size (by decide) (by decide)
  obtain ⟨_, _, _, _, _, _, _, _, vector⟩ := h.via.2.1
  change Core.Output.Holds ready.mem (sp + 288#64) (reader 20)
    (reader 20 + word hash.length) hash at vector
  rw [size] at vector
  have space := h.stack.storage.2.1.withReader h.stack.storage.2.2 (h.space size)
  have head := h.stack.header
  rw [stackEnd, depth] at head
  have kept {a : Word} {n : Nat} (fit : a.toNat + n ≤ 0x4000000) :
      Span (inserting live (reader 20) 20 items) a n :=
    (held fit).mono fun _ h => .inl (.inl h)
  apply Eval.Payload.Sequence.spareInputs _ (show sp = low + 136 from rfl)
    (writable (by decide) (by decide)) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))
  refine ⟨hdr.image, executable (by decide) (by decide +kernel), kept (by decide +kernel),
    env.copy.alloc.mapped, env.copy.entry,
    ⟨readable (by decide), writable (by decide) (by decide), kept (by decide)⟩,
    ⟨readable (by decide), writable (by decide) (by decide), kept (by decide), by decide⟩,
    ⟨readable (by decide), writable (by decide) (by decide), kept (by decide),
      separate (by decide) (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩,
    hdr.main, hdr.minimal, hdr.alt, head, space.2.1, ⟨by decide, by decide⟩, by decide,
    vector, ⟨by omega, by omega, size.le⟩,
    readable (by decide), Core.StackItems.prior _ (Eval.Payload.bufferLive space.2.2), ?_⟩
  exact ⟨separate (by decide) (by decide) (by decide),
    separate (by decide) (by decide) (by decide), separate (by decide) (by decide) (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
