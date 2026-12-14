import BtcLean.Impl.ISA.RV64.ParseComplete
import BtcLean.Impl.ISA.RV64.ScanResult

/-!
  # Stack permissions for RV64 tokenizer callers

  ScriptHasOpSuccess and IsPushOnlyScript use the same receiver,
  link spill and incoming slice. Only the first looks up the success
  flag for a published token.

  Checked claims:
  * The caller stack supplies both Next entry and push accesses.
  * The original link and reads outside the combined frame survive
    each checked tokenizer return.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

/-- The local tokenizer has executable text, aligned stack slots
and access to the original script and lookup tables. -/
structure NextAccess (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop where
  /-- The tokenizer code is executable. -/
  next : TextAccess p btcdRV64NextBase btcdRV64Next.size
  /-- The scanner can reload its link and tokenizer. -/
  read : Span p.readable sp 120
  /-- The scanner can initialize and update its tokenizer. -/
  write : Span p.writable sp 120
  /-- Its stack is word aligned. -/
  aligned : sp.toNat % 8 = 0
  /-- Next may save its link. -/
  spill : DataAccess p.writable (Next.frame sp) 8
  /-- Next may reload its link. -/
  reload : DataAccess p.readable (Next.frame sp) 8
  /-- The nested writes miss the tokenizer instructions. -/
  code : Clear sp btcdRV64NextBase btcdRV64Next.size
  /-- The script and tables are separate from both frames. -/
  tables : OutsideTables (Next.frame sp) 224 data bytes.length
    btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
  /-- Both stack checks may read the guard. -/
  guard : DataAccess p.readable (g + 16) 8
  /-- The stack checks retain the same guard. -/
  safe : Clear sp (g + 16) 8
  /-- Next may check the runtime's barrier flag. -/
  barrier : DataAccess p.readable btcdRV64Barrier 4
  /-- Neither frame changes the flag. -/
  flag : Clear sp btcdRV64Barrier 4
  /-- Each in-range byte permits the tokenizer's lookup. -/
  lookup : ∀ i (hi : i < bytes.length), Next.LookupAccess p data bytes.length bytes[i]
  /-- The scanner can read each opcode from its record. -/
  opcode : ∀ op, DataAccess p.readable (record btcdRV64OpcodesBase op) 1

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp g data : Word} {bytes : List UInt8} {pos cap : Nat}

/-- A tokenizer call keeps the outer link and all external reads
when the two frames have their common RV64 layout. -/
theorem savedAfter {ra : Word} {out : Memory} (stack : r 2 = sp) (tok : r 10 = sp + 16)
    (frame : Framed m heap (Next.frame sp) 224) (saved : readLE heap sp 8 = ra)
    (kept : Next.Preserves r heap out) :
    Framed m out (Next.frame sp) 224 ∧ readLE out sp 8 = ra := by
  unfold Next.Preserves at kept
  rw [stack, tok] at kept
  have same (a : Word) (n : Nat) (safe : (Next.writes sp (sp + 16)).Away a n) :
      readLE out a n = readLE heap a n :=
    kept _ _ safe.2.2 (fun i hi => le_trans (by decide : 8 ≤ 104) (safe.1 i hi)) safe.2.1
  exact ⟨fun a n clear => (same a n (Clear.nested clear)).trans (frame a n clear),
    (same _ _ (caller_away sp)).trans saved⟩

/-- The combined stack separation covers the scanner's 120-byte area. -/
theorem NextAccess.outerTables (h : NextAccess p sp g data bytes) :
    OutsideTables sp 120 data bytes.length btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase := by
  have out := h.tables.field 104 120 (by decide)
  rwa [Next.frame, BitVec.add_assoc, show (-104 : Word) + BitVec.ofNat 64 104 = 0 by decide,
    show sp + 0 = sp from BitVec.add_zero _] at out

/-- The scanner's local tokenizer and link spill satisfy the checked
entry to Next, including the normal exhaustion case. -/
theorem NextAccess.entry (h : NextAccess p sp (r 27) data bytes)
    (stack : r 2 = sp) (tok : r 10 = sp + 16) :
    Next.EntryAccess p r := by
  refine ⟨h.next, h.guard, by rw [stack]; exact h.spill, by rw [stack]; exact h.reload, ?_, ?_⟩
  · rw [tok]
    exact h.read.field 16 88 (by decide)
  · rw [tok]
    exact (Spend.rvSlot (n := 8) h.read h.aligned (by decide) (by decide) (by decide)).1

/-- Each live cursor has the permissions to read a token, including
the additional outgoing slot used for a push. -/
theorem NextAccess.push (h : NextAccess p sp (r 27) data bytes)
    (link : r 1 &&& ~~~1 = r 1) (stack : r 2 = sp) (tok : r 10 = sp + 16)
    (code : Mapped btcdRV64NextBase btcdRV64Next m)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (input : Input m (sp + 16) data btcdRV64Slot btcdRV64OpcodesBase btcdRV64SuccessBase
      btcdRV64Barrier bytes pos cap) (lt : pos < bytes.length)
    (bound : bytes.length < 2 ^ 31) (fits : bytes.length ≤ cap) (limit : cap < 2 ^ 63) :
    Next.PushAccess p r m data bytes pos cap lt := by
  have addr : Next.frame sp + 112 = sp + 8 := by
    rw [Next.frame, BitVec.add_assoc]
    rfl
  refine ⟨bound, fits, limit, h.entry stack tok, h.lookup pos lt, ?_, ?_, h.barrier, code,
    by rwa [stack], link, by rwa [tok], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tok]
    exact h.write.field 16 88 (by decide)
  · rw [stack, addr]
    exact Spend.rvSlot h.write h.aligned (by decide) (by decide) (by decide)
  · rw [stack, tok]
    refine ⟨(Parse.below sp).field 16 88 (by decide), ?_, ?_⟩
    · simpa using h.tables.field 0 8 (by decide)
    · exact fun i hi => le_trans (by decide : 8 ≤ 224) (h.flag i hi)
  · rw [stack, tok, addr]
    exact ⟨DisjointRead.atOffsets _ (by decide), h.outerTables.field 8 8 (by decide),
      h.flag.outer.storeField 8 8 (by decide)⟩
  · rw [tok]
    exact h.outerTables.field 16 88 (by decide)
  · rw [tok]
    exact h.flag.outer.storeField 16 88 (by decide)
  · rw [stack]
    exact fun i hi => le_trans (by decide : 8 ≤ 224) (h.code i hi)
  · rw [tok]
    exact h.code.outer.storeField 16 88 (by decide)

end BtcLean.Impl.ISA.RV64.Scan
