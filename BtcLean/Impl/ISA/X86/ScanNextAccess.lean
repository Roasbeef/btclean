import BtcLean.Impl.ISA.X86.ScanEntryAccess

/-!
  # Shared x86-64 scanner access to Next

  ScriptHasOpSuccess and IsPushOnlyScript each place their tokenizer
  at the same offset. Measure slots from the bottom of the shared stack footprint. Each
  Next call pushes its return PC at offset 120. The saved frame pointer,
  opcode record, receiver spill and tokenizer occupy disjoint slots.

  Checked claims:
  * Combined permissions supply the scanner and nested call fields.
  * The pushed link preserves the tokenizer and its live input bytes.
  * The nested push paths access the header, capacity and live tables
    with the required stack space and canonical return PC.
-/

namespace BtcLean.Impl.ISA.X86.Scan

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead Apart readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 16384

/-- The tokenizer, stack, guard, script and lookup tables for
a scanner with the runtime write barrier disabled. -/
structure NextAccess (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop where
  /-- The linked tokenizer is executable. -/
  next : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- The scanner and tokenizer may read their stack slots. -/
  read : UserSpan p.readable (bottom sp) 248
  /-- The scanner and tokenizer may write their stack slots. -/
  write : UserSpan p.writable (bottom sp) 248
  /-- Neither frame overlaps Next. -/
  code : Clear sp btcdAMD64NextBase btcdAMD64Next.size
  /-- The live script and lookup tables miss both frames. -/
  tables : OutsideTables (bottom sp) 248 data bytes.length
    btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
  /-- The guard for both stack checks is readable. -/
  guard : UserSpan p.readable (g + 16) 8
  /-- Neither frame can overwrite the guard. -/
  safe : Clear sp (g + 16) 8
  /-- Next can test the barrier flag. -/
  barrier : UserSpan p.readable btcdAMD64Barrier 4
  /-- Neither frame can overwrite the flag. -/
  flag : Clear sp btcdAMD64Barrier 4
  /-- Each in-range byte permits the tokenizer's lookup. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]
  /-- The scanner may read the selected opcode. -/
  opcode : ∀ op, UserSpan p.readable (record btcdAMD64OpcodesBase op) 1

variable {p : Permissions} {m : Memory} {r : Nat → Word}
  {sp g data : Word} {bytes : List UInt8} {pos cap : Nat} {permit : Word → Prop}

/-- The base of the outer scanner frame is at offset 128. -/
theorem outerAddr (sp : Word) : bottom sp + word 128 = sp := by
  simp [bottom, Next.frame, word, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- The scanner's call pushes its link at offset 120. -/
theorem callAddr (sp : Word) : bottom sp + word 120 = sp - 8 := by
  simp [bottom, Next.frame, word, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- The nested frame pointer, opcode record and receiver spill have
fixed addresses in the caller's stack area. -/
theorem slotAddrs (sp : Word) :
    bottom sp + word 112 = sp - 8 - 8 ∧ bottom sp + word 80 = Next.frame (sp - 8) + 72 ∧
    bottom sp + word 128 = Next.frame (sp - 8) + 120 := by
  simp [bottom, Next.frame, word, BitVec.sub_eq_add_neg, BitVec.add_assoc]

/-- The outer scanner frame and its spill slots inherit access. -/
theorem outerSpan (h : UserSpan permit (bottom sp) 248) : UserSpan permit sp 120 := by
  have outer := h.field 128 120 (by decide)
  erw [outerAddr] at outer
  exact outer

/-- The pushed scanner link inherits access. -/
theorem callSpan (h : UserSpan permit (bottom sp) 248) : UserSpan permit (sp - 8) 8 := by
  have slot := h.field 120 8 (by decide)
  erw [callAddr] at slot
  exact slot

/-- The scanner's initialized tokenizer is separate from the live script
and lookup tables. -/
theorem NextAccess.outerTables (h : NextAccess p sp g data bytes) :
    OutsideTables sp 120 data bytes.length btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase := by
  have out := h.tables.field 128 120 (by decide)
  erw [outerAddr] at out
  exact out

/-- Each of the four modified stack words misses the tokenizer, input
bytes, tables and barrier flag. -/
theorem NextAccess.slot (h : NextAccess p sp g data bytes) (off : Nat)
    (which : off = 80 ∨ off = 112 ∨ off = 120 ∨ off = 128) :
    StackSlot (bottom sp + word off) (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase
      btcdAMD64SuccessBase btcdAMD64Barrier bytes.length := by
  have fits : off + 8 ≤ 248 := by omega
  refine ⟨?_, h.tables.field off 8 fits, DisjointRead.storeField h.flag off 8 fits⟩
  have apart : Apart (bottom sp + word off) (bottom sp + (word 128 + 8)) 88 :=
    DisjointRead.atOffsets _ (by rcases which with rfl | rfl | rfl | rfl <;> decide)
  rwa [← BitVec.add_assoc, outerAddr] at apart

/-- The CALL instruction preserves the represented suffix and receiver. -/
theorem NextAccess.pushed {link : Word} (h : NextAccess p sp g data bytes)
    (input : Input m (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) :
    Input (store64 m (sp - 8) link) (sp + 8) data btcdAMD64Slot
      btcdAMD64OpcodesBase btcdAMD64SuccessBase btcdAMD64Barrier bytes pos cap := by
  have slot := h.slot 120 (by decide)
  rw [callAddr] at slot
  exact input.spill slot _

/-- Both the stopped and successful cases can enter Next, save RBP
and reload the link and tokenizer header. -/
theorem NextAccess.entry (h : NextAccess p sp g data bytes)
    (top : r 4 = sp - 8) (tok : r 0 = sp + 8) (thread : r 14 = g) :
    Next.EntryAccess p r := by
  obtain ⟨base, _, _⟩ := slotAddrs sp
  refine ⟨h.next, by rw [thread]; exact h.guard, ?_, ?_, ?_, ?_⟩
  · rw [top, ← base]
    exact h.write.field 112 8 (by decide)
  · rw [top, ← base]
    exact h.read.field 112 8 (by decide)
  · rw [top]
    exact callSpan h.read
  · rw [tok]
    exact (outerSpan h.read).field 8 88 (by decide)

/-- The represented cursor and scanner permissions supply every premise
of the checked token reader at a live script byte. -/
theorem NextAccess.push (h : NextAccess p sp g data bytes)
    (top : r 4 = sp - 8) (tok : r 0 = sp + 8) (thread : r 14 = g)
    (low : r 46 = 0) (high : r 47 = 0)
    (next : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat)
    (link : (readLE m (sp - 8) 8).toNat < 2 ^ 47)
    (input : Input m (sp + 8) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
      btcdAMD64Barrier bytes pos cap) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt := by
  obtain ⟨base, recordSlot, spill⟩ := slotAddrs sp
  refine ⟨bound, fits, limit, h.entry top tok thread, h.lookup pos lt, ?_, ?_, ?_, h.barrier,
    next, by rwa [thread, top], by rwa [top], ?_, by rwa [tok],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, low, high⟩
  · rw [tok]
    exact (outerSpan h.write).field 8 88 (by decide)
  · rw [top, ← spill]
    exact h.write.field 128 8 (by decide)
  · rw [top, ← recordSlot]
    exact ⟨h.write.field 80 8 (by decide), h.read.field 80 8 (by decide)⟩
  · rw [tok, top, BitVec.sub_eq_add_neg]
    exact DisjointRead.atOffsets _ (by decide)
  · rw [top, tok, ← base]
    exact h.slot 112 (by decide)
  · rw [top, tok, ← spill]
    exact h.slot 128 (by decide)
  · rw [top, tok, ← recordSlot]
    exact h.slot 80 (by decide)
  · rw [tok]
    exact h.outerTables.field 8 88 (by decide)
  · rw [tok]
    exact h.flag.outer.storeField 8 88 (by decide)
  · rw [top, ← base]
    exact DisjointRead.storeField h.code 112 8 (by decide)
  · rw [tok]
    exact h.code.outer.storeField 8 88 (by decide)
  · rw [top, ← spill]
    exact DisjointRead.storeField h.code 128 8 (by decide)
  · rw [top, ← recordSlot]
    exact DisjointRead.storeField h.code 80 8 (by decide)

variable {heap out : Memory} {ra bp target : Word}

/-- Next sees the original stack guard even after the call pushed a link. -/
theorem NextAccess.room (h : NextAccess p sp g data bytes)
    (keep : Framed m heap (bottom sp) 248)
    (room : (readLE m (g + 16) 8).toNat < (sp - 8).toNat) :
    (readLE (store64 heap (sp - 8) target) (g + 16) 8).toNat < (sp - 8).toNat := by
  rw [h.safe.call.read_store, keep _ _ h.safe]
  exact room

/-- The checked tokenizer's writes and the return-address push preserve
the scanner's saved RBP, return PC and every read outside both frames. -/
theorem NextAccess.savedAfter (h : NextAccess p sp g data bytes)
    (top : r 4 = sp - 8) (tok : r 0 = sp + 8)
    (keep : Framed m heap (bottom sp) 248) (saved : readLE heap (sp + 96) 8 = bp)
    (link : readLE heap (sp + 104) 8 = ra)
    (kept : Next.Preserves r (store64 heap (sp - 8) target) out) :
    Framed m out (bottom sp) 248 ∧ readLE out (sp + 96) 8 = bp ∧
      readLE out (sp + 104) 8 = ra := by
  unfold Next.Preserves at kept
  rw [top, tok] at kept
  obtain ⟨base, recordSlot, _⟩ := slotAddrs sp
  have same (a : Word) (n : Nat) (off : (Next.writes (sp - 8) (sp + 8)).Away a n) :
      readLE out a n = readLE (store64 heap (sp - 8) target) a n := by
    have frame : DisjointRead (bottom sp) 120 a n := off.1
    refine kept _ _ off.2.2 ?_ off.2.1 ?_
    · rw [← base]
      exact DisjointRead.storeField frame 112 8 (by decide)
    · rw [← recordSlot]
      exact DisjointRead.storeField frame 80 8 (by decide)
  have nested : (Next.writes (sp - 8) (sp + 8)).Preserves
      (fun x => x.toNat < 2 ^ 47 ∧ p.readable x) (store64 heap (sp - 8) target) out :=
    fun a n _ off => same a n off
  have read := outerSpan h.read
  refine ⟨?_, (saved_after nested (read.field 96 8 (by decide)) (.inl rfl)).trans saved,
    (saved_after nested (read.field 104 8 (by decide)) (.inr rfl)).trans link⟩
  intro a n off
  rw [same _ _ (Clear.nested off), (Clear.call off).read_store, keep _ _ off]

end BtcLean.Impl.ISA.X86.Scan
