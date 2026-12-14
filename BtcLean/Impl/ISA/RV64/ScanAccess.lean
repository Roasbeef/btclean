import BtcLean.Impl.ISA.RV64.ParseComplete
import BtcLean.Impl.ISA.RV64.ScanResult

/-!
  # Checked entry to the RV64 ScriptHasOpSuccess scanner

  The scanner allocates 104 bytes and saves the data pointer in its
  incoming argument area. The nested tokenizer spills its saved link
  104 bytes below the scanner frame.

  Checked claims:
  * The scanner reaches the loop with an initialized tokenizer on a
    sufficient stack. The stack check and all stores have permission.
  * The frame layout supplies the Next entry and push permissions.
-/

namespace BtcLean.Impl.ISA.RV64.Scan

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

/-- The scanner and Next have executable text, aligned stack slots
and access to the original script and lookup tables. -/
structure Access (p : Permissions) (sp g data : Word) (bytes : List UInt8) : Prop where
  /-- The scanner code is executable. -/
  scan : TextAccess p btcdRV64ScanBase btcdRV64Scan.size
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
  /-- The scanner frame misses the scanner instructions. -/
  separate : DisjointRead sp 120 btcdRV64ScanBase btcdRV64Scan.size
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
  /-- The scanner can read each linked success flag. -/
  hit : ∀ op : UInt8, DataAccess p.readable (btcdRV64SuccessBase + op.toBitVec.zeroExtend 64) 1

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp g data : Word} {bytes : List UInt8} {pos cap : Nat}

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m)
    (safe : DisjointRead sp 120 btcdRV64ScanBase btcdRV64Scan.size)
    (frame : Framed m heap sp 120)
    (run : Mapped btcdRV64ScanBase btcdRV64Scan heap →
      Framed m heap sp 120 → CheckedArrives p ⟨addr, r, heap⟩ post) :
    CheckedArrives p ⟨addr, r, heap⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "save " mapped:ident safe:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (refine ⟨Spend.rvSlot $write $aligned (by decide) (by decide) (by decide), ?_⟩
     apply resume $mapped $safe
     · exact Framed.write (by decide) (by assumption)
     intro live written
     rv_block live 106))

/-- With sufficient stack the scanner reaches its first loop iteration
after saving the original link and initializing a fresh tokenizer. -/
theorem start (mapped : Mapped btcdRV64ScanBase btcdRV64Scan m)
    (access : Access p sp (r 27) (r 10) bytes) (stack : r 2 + (-104) = sp)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64ScanBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ScanBase + 106 ∧ t.regs 2 = sp ∧ t.regs 5 = sp + 16 ∧
      t.regs 27 = r 27 ∧ t.mem = initMemory sp r m) := by
  have ex := access.scan
  have safe := access.separate
  have write := access.write
  have aligned := access.aligned
  have link : DataAccess p.writable sp 8 := ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  rv_block mapped
  refine ⟨access.guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  rw [stack]
  refine ⟨link, ?_⟩
  have prior : Mapped btcdRV64ScanBase btcdRV64Scan (store64 m sp (r 1)) :=
    mapped.afterStore 8 _ (fun i hi => le_trans (by decide : 8 ≤ 120) (safe i hi))
  rv_block prior
  rw [stack, store64_twice]
  refine ⟨link, ?_⟩
  have first : Framed m (store64 m sp (r 1)) sp 120 := by
    intro a n off
    exact (show DisjointRead sp 8 a n from fun i hi =>
      le_trans (by decide : 8 ≤ 120) (off i hi)).read_store _ _
  rv_block prior
  iterate 16
    simp (config := { failIfUnchanged := false }) only
      [BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, store64]
    save mapped safe write aligned
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl⟩

/-- The combined stack separation covers the scanner's 120-byte area. -/
theorem Access.outerTables (h : Access p sp g data bytes) :
    OutsideTables sp 120 data bytes.length btcdRV64Slot btcdRV64OpcodesBase
      btcdRV64SuccessBase := by
  have out := h.tables.field 104 120 (by decide)
  rwa [Next.frame, BitVec.add_assoc, show (-104 : Word) + BitVec.ofNat 64 104 = 0 by decide,
    show sp + 0 = sp from BitVec.add_zero _] at out

/-- The scanner's local tokenizer and link spill satisfy the checked
entry to Next, including the normal exhaustion case. -/
theorem Access.entry (h : Access p sp (r 27) data bytes)
    (stack : r 2 = sp) (tok : r 10 = sp + 16) :
    Next.EntryAccess p r := by
  refine ⟨h.next, h.guard, by rw [stack]; exact h.spill, by rw [stack]; exact h.reload, ?_, ?_⟩
  · rw [tok]
    exact h.read.field 16 88 (by decide)
  · rw [tok]
    exact (Spend.rvSlot (n := 8) h.read h.aligned (by decide) (by decide) (by decide)).1

/-- Each live cursor has the permissions to read a token, including
the additional outgoing slot used for a push. -/
theorem Access.push (h : Access p sp (r 27) data bytes)
    (link : r 1 = btcdRV64ScanBase + 112) (stack : r 2 = sp) (tok : r 10 = sp + 16)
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
    by rwa [stack], by rw [link]; decide +kernel, by rwa [tok], ?_, ?_, ?_, ?_, ?_, ?_⟩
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
