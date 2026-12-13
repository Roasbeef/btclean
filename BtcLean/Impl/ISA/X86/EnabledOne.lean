import BtcLean.Impl.ISA.X86.LogThree
import BtcLean.Impl.ISA.ProtectedInput

/-!
  # A width-one token with the Go write barrier enabled on x86-64

  Checked claims:
  * The linked entry returns true with the next cursor, incremented
    ordinal, live tables, empty data and the expected opcode record.
  * The buffer contains the new record and the original two pointers.
    Other protected reads outside the receiver and entry spill survive.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE Apart DisjointRead)
open BtcLean.Impl.Btcd.RiscV.OpcodeTable (width)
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
theorem returns_one_capacity (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (spill : OutsideTables (r 4 - 8) 8 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (noAlias : Apart (r 4 - 8) btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (low : r 46 = 0) (high : r 47 = 0) (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : ProtectedInput protect (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase bytes.length)
    (image : Span protect btcdAMD64NextBase btcdAMD64Next.size)
    (back : Span protect (r 4 - 8) 8)
    (caller : Span protect (r 4) 8)
    (ready : Available true respond protect saved machine p start limit (bumped r m pos)
      (frame (r 4)) (r 14) (btcdAMD64NextBase + 133) fs)
    (one : width bytes[pos] = 1) :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
      Recorded t.mem p (selected true p start limit)
        [record btcdAMD64OpcodesBase bytes[pos], readLE m (r 0 + 40) 8,
          readLE m (r 0 + 48) 8] ∧
      (∀ a n, Span protect a n → Apart (r 4 - 8) a n →
        DisjointRead (r 0) 88 a n → readLE t.mem a n = readLE m a n) ∧
      readLE t.mem (r 0 + 16) 8 = readLE m (r 0 + 16) 8 ∧
      OneResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        bytes pos bytes[pos]) := by
  obtain ⟨⟨pc, u, flags, heap, segment⟩, path, eq, mem, sp, thread, tok, ptr, seg, lo, hi⟩ :=
    arrives_one r f m fs data bytes pos lt bound mapped stack code obj view live
      spill safe text clear flag noAlias one
  dsimp only at eq mem sp thread tok ptr seg lo hi
  rw [ite_eq_right enabled] at eq
  subst pc heap segment
  obtain ⟨next, bp, ra⟩ := bumped_frame r m pos mapped code obj text ret
  have run := logThree u flags _ fs _ _ _ next image (tok.symm ▸ input.receiver)
    (tok.symm ▸ text) sp caller back (tok.symm ▸ obj.flip) (tok.symm ▸ ret)
    bp ra (lo.trans low) (hi.trans high) (by
      rw [sp, thread]
      exact ready)
  apply WithCalls.prepend (Through.native path)
  apply WithCalls.map run
  rintro t ⟨exit, rsp, rbp, g, tls, l, h, ok, logged, mem, keep, out⟩
  rw [tok, ptr] at out logged
  refine ⟨exit, rsp, rbp, g.trans thread, tls, l, h, ok, ?_, ?_, ?_, ?_⟩
  · have old : readLE (bumped r m pos) (r 0 + 40) 8 = readLE m (r 0 + 40) 8 ∧
        readLE (bumped r m pos) (r 0 + 48) 8 = readLE m (r 0 + 48) 8 :=
      old_pointers (pos := pos) obj _ _
    rwa [old.1, old.2] at logged
  · intro a n covered slot away
    rw [out, published_read away, keep.read covered]
    exact ((away.storeField 28 4 (by decide)).read_store _ _).trans
      (read_advanced slot (away.storeField 32 4 (by decide)) _ _ _)
  · have capacity : readLE mem (r 0 + 16) 8 = readLE (bumped r m pos) (r 0 + 16) 8 :=
      keep.read (input.receiver.field 16 8 (by decide))
    rw [out]
    dsimp only [Btcd.RiscV.Tokenizer.publishOne, Btcd.RiscV.store64]
    simp (disch := decide) only [DisjointRead.read_field]
    rw [capacity]
    dsimp only [bumped, Btcd.RiscV.Tokenizer.advanceCursor, advanced]
    simp (disch := decide) only [DisjointRead.read_field]
    exact (obj.field 16 8 (by decide)).read_store _ _
  · rw [out]
    have vals : ScriptView (advanced r m) (r 0) data bytes pos ∧
        LiveTables (advanced r m) btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase :=
      after_advance view live obj spill safe _ _
    refine input.one lt bound vals.1 vals.2 safe one (advanced_ordinal r m) ?_ keep
    have clearSlot : Apart (r 4 - 8) (r 0 + 72) 8 := obj.field 72 8 (by decide)
    rw [advanced, read_advanced clearSlot (DisjointRead.atOffsets _ (by decide))]
    exact clear

/-- With the barrier enabled and space for a request after any flush,
a width-one read returns the expected token, records the overwritten
pointers and preserves disjoint caller reads. -/
theorem returns_one_of_barrier_enabled (r : Nat → Word) (f : Flags) (m : Memory) (fs data : Word)
    (bytes : List UInt8) (pos : Nat) (lt : pos < bytes.length) (bound : bytes.length < 2 ^ 31)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (view : ScriptView m (r 0) data bytes pos)
    (live : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (spill : OutsideTables (r 4 - 8) 8 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (safe : OutsideTables (r 0) 88 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (clear : readLE m (r 0 + 72) 8 = 0)
    (flag : DisjointRead (r 0) 88 btcdAMD64Barrier 4)
    (noAlias : Apart (r 4 - 8) btcdAMD64Barrier 4)
    (enabled : readLE m btcdAMD64Barrier 4 ≠ 0)
    (low : r 46 = 0) (high : r 47 = 0) (ret : DisjointRead (r 0) 88 (r 4) 8)
    (input : ProtectedInput protect (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase bytes.length)
    (image : Span protect btcdAMD64NextBase btcdAMD64Next.size)
    (back : Span protect (r 4 - 8) 8)
    (caller : Span protect (r 4) 8)
    (ready : Available true respond protect saved machine p start limit (bumped r m pos)
      (frame (r 4)) (r 14) (btcdAMD64NextBase + 133) fs)
    (one : width bytes[pos] = 1) :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
      Recorded t.mem p (selected true p start limit)
        [record btcdAMD64OpcodesBase bytes[pos], readLE m (r 0 + 40) 8,
          readLE m (r 0 + 48) 8] ∧
      (∀ a n, Span protect a n → Apart (r 4 - 8) a n →
        DisjointRead (r 0) 88 a n → readLE t.mem a n = readLE m a n) ∧
      OneResult m t.mem (r 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
        bytes pos bytes[pos]) := by
  apply WithCalls.map (returns_one_capacity r f m fs data bytes pos lt bound mapped stack
    code obj view live spill safe text clear flag noAlias enabled
    low high ret input image back caller ready one)
  rintro t ⟨exit, endSP, endBP, g, seg, l, h, ok, logged, same, _, result⟩
  exact ⟨exit, endSP, endBP, g, seg, l, h, ok, logged, same, result⟩

end BtcLean.Impl.ISA.X86.Next
