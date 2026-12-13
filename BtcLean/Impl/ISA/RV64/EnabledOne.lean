import BtcLean.Impl.ISA.RV64.LogThree
import BtcLean.Impl.ISA.ProtectedInput

/-!
  # A width-one token with the Go write barrier enabled on RV64

  Checked claims:
  * The linked entry returns true with the next cursor, incremented
    ordinal, live tables, empty data and the expected opcode record.
  * The buffer contains the new record and the original two pointers.
    Other protected reads outside the receiver and entry spill survive.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

variable {respond : State → Option State} {protect saved : Word → Prop}
  {machine p start limit : Word}

/-- With the barrier enabled and space for a request after any flush,
a width-one read returns the expected token, records the overwritten
pointers and preserves the original script capacity and caller reads. -/
theorem returns_one_capacity (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (spill : OutsideTables (frame (r 2)) 8 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (noAlias : Apart (frame (r 2)) btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (input : ProtectedInput protect (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase bytes.length)
    (image : Span protect btcdRV64NextBase btcdRV64Next.size)
    (back : Span protect (frame (r 2)) 8)
    (tramp : Mapped btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline m)
    (trampCode : Apart (frame (r 2)) btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline.size)
    (trampText : DisjointRead (r 10) 88 btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline.size)
    (ready : Available true respond protect saved machine p start limit (bumped r m pos)
      (frame (r 2)) (r 27) (btcdRV64NextBase + 158))
    (one : OpcodeTable.width bytes[pos] = 1) :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Recorded t.mem p (selected true p start limit)
        [record btcdRV64OpcodesBase bytes[pos], readLE m (r 10 + 40) 8,
          readLE m (r 10 + 48) 8] ∧
      (∀ a n, Span protect a n → Apart (frame (r 2)) a n →
        DisjointRead (r 10) 88 a n → readLE t.mem a n = readLE m a n) ∧
      readLE t.mem (r 10 + 16) 8 = readLE m (r 10 + 16) 8 ∧
      OneResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        bytes pos bytes[pos]) := by
  obtain ⟨⟨pc, u, heap⟩, path, eq, mem, sp, thread, tok, ptr⟩ :=
    arrives_one r m data bytes pos lt bound mapped stack code obj view live
      spill safe text clear flag noAlias one
  dsimp only at eq mem sp thread tok ptr
  rw [ite_eq_right enabled] at eq
  subst pc heap
  obtain ⟨next, ra⟩ := bumped_frame r m pos mapped code obj text
  have jump := (bumped_frame r m pos tramp trampCode obj trampText).1
  have run := logThree u _ _ _ next image (tok.symm ▸ input.receiver)
    (tok.symm ▸ text) sp back (tok.symm ▸ obj.flip) ra aligned jump
    (by
      rw [sp, thread]
      exact ready)
  apply WithCalls.prepend (Through.native path)
  apply WithCalls.map run
  rintro t ⟨exit, link, rsp, g, ok, logged, mem, keep, out⟩
  rw [tok, ptr] at out logged
  refine ⟨exit, link, rsp, g.trans thread, ok, ?_, ?_, ?_, ?_⟩
  · have old : readLE (bumped r m pos) (r 10 + 40) 8 = readLE m (r 10 + 40) 8 ∧
        readLE (bumped r m pos) (r 10 + 48) 8 = readLE m (r 10 + 48) 8 :=
      old_pointers (pos := pos) obj _ _
    rwa [old.1, old.2] at logged
  · intro a n covered slot away
    rw [out, published_read away, keep.read covered]
    exact ((away.storeField 28 4 (by decide)).read_store _ _).trans
      (read_advanced slot (away.storeField 32 4 (by decide)) _ _ _)
  · have capacity : readLE mem (r 10 + 16) 8 = readLE (bumped r m pos) (r 10 + 16) 8 :=
      keep.read (input.receiver.field 16 8 (by decide))
    rw [out]
    dsimp only [Btcd.RiscV.Tokenizer.publishOne, Btcd.RiscV.store64]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [capacity]
    dsimp only [bumped, Btcd.RiscV.Tokenizer.advanceCursor, advanced]
    simp (disch := decide) only [DisjointRead.read_field]
    exact (obj.field 16 8 (by decide)).read_store _ _
  · rw [out]
    have vals : ScriptView (advanced r m) (r 10) data bytes pos ∧
        LiveTables (advanced r m) btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase :=
      after_advance view live obj spill safe _ _
    refine input.one lt bound vals.1 vals.2 safe one (advanced_ordinal r m) ?_ keep
    have clearSlot : Apart (frame (r 2)) (r 10 + 72) 8 := obj.field 72 8 (by decide)
    rw [advanced, read_advanced clearSlot (DisjointRead.atOffsets _ (by decide))]
    exact clear

/-- With the barrier enabled and space for a request after any flush,
a width-one read returns the expected token, records the overwritten
pointers and preserves disjoint caller reads. -/
theorem returns_one_of_barrier_enabled (r : Nat → Word) (m : Memory) (data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1)
    (view : ScriptView m (r 10) data bytes pos)
    (live : LiveTables m btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (spill : OutsideTables (frame (r 2)) 8 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (safe : OutsideTables (r 10) 88 data bytes.length
      btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (clear : readLE m (r 10 + 72) 8 = 0)
    (flag : DisjointRead (r 10) 88 btcdRV64Barrier 4)
    (noAlias : Apart (frame (r 2)) btcdRV64Barrier 4)
    (enabled : readLE m btcdRV64Barrier 4 ≠ 0)
    (input : ProtectedInput protect (r 10) data btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase bytes.length)
    (image : Span protect btcdRV64NextBase btcdRV64Next.size)
    (back : Span protect (frame (r 2)) 8)
    (tramp : Mapped btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline m)
    (trampCode : Apart (frame (r 2)) btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline.size)
    (trampText : DisjointRead (r 10) 88 btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline.size)
    (ready : Available true respond protect saved machine p start limit (bumped r m pos)
      (frame (r 2)) (r 27) (btcdRV64NextBase + 158))
    (one : OpcodeTable.width bytes[pos] = 1) :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Recorded t.mem p (selected true p start limit)
        [record btcdRV64OpcodesBase bytes[pos], readLE m (r 10 + 40) 8,
          readLE m (r 10 + 48) 8] ∧
      (∀ a n, Span protect a n → Apart (frame (r 2)) a n →
        DisjointRead (r 10) 88 a n → readLE t.mem a n = readLE m a n) ∧
      OneResult m t.mem (r 10) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
        bytes pos bytes[pos]) := by
  apply WithCalls.map (returns_one_capacity r m data bytes pos lt bound mapped stack
    code obj aligned view live spill safe text clear flag noAlias enabled
    input image back tramp trampCode trampText ready one)
  rintro t ⟨exit, link, endSP, g, ok, logged, same, _, result⟩
  exact ⟨exit, link, endSP, g, ok, logged, same, result⟩

end BtcLean.Impl.ISA.RV64.Next
