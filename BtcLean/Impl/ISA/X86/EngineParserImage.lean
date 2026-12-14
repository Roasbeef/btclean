import BtcLean.Impl.ISA.X86.EngineAdvance

/-!
  # Shared inputs for the two x86-64 constructor parser calls

  The linked parser and tokenizer, stack guard and initialized opcode
  tables are common to both iterations. Only the script slice changes.

  Checked claims:
  * Preserving live reads outside the constructor frame keeps every
    record, the opcode table pointer and all success flags intact.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 16384

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {g sp data : Word}
  {bytes : List UInt8}

/-- The constructor protects the linked code, guard and initialized
tables while allocating and parsing both script slices. -/
structure ParserImage (p : Permissions) (live : Word → Prop) (m : Memory) (sp g : Word) : Prop where
  /-- The linked parser is loaded and protected. -/
  parser : Loaded live sp m btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses
    (UserSpan p.executable btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses.size)
  /-- The linked tokenizer is loaded and protected. -/
  next : Loaded live sp m btcdAMD64NextBase btcdAMD64Next
    (UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size)
  /-- The guard is stable at the calls. -/
  guard : Span live (g + 16) 8
  /-- The guard is outside the constructor spills. -/
  apart : DisjointRead sp 296 (g + 16) 8
  /-- There is enough stack for the nested Next call. -/
  room : (readLE m (g + 16) 8).toNat < (child sp).toNat
  /-- The initialized table pointer is live through allocation. -/
  pointer : Span live btcdAMD64Slot 8
  /-- All records are live through allocation. -/
  records : Span live btcdAMD64OpcodesBase (256 * 32)
  /-- The success flags are live through allocation. -/
  hits : Span live btcdAMD64SuccessBase 256
  /-- The initialized linked tables match the tokenizer. -/
  tables : LiveTables m btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase

/-- The table pointer and every opcode record and success byte are
unchanged after the constructor's stores and external responses. -/
theorem ParserImage.afterTables (ctx : ParserImage p live m sp g)
    (outside : OutsideTables sp 296 data bytes.length
      btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase)
    (kept : Preserved live sp 296 m heap) :
    LiveTables heap btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase := by
  refine ⟨(kept _ _ ctx.pointer outside.2.1).trans ctx.tables.1, ?_⟩
  intro op
  obtain ⟨opcode, width, hit⟩ := ctx.tables.2 op
  have small := op.toNat_lt
  have eq : op.toBitVec.zeroExtend 64 = word op.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [word]
  have row : Span live (record btcdAMD64OpcodesBase op) 32 := by
    have h := ctx.records.field (op.toNat * 32) 32 (by omega)
    rw [record, eq, word]
    rw [BitVec.ofNat_mul] at h
    exact h
  refine ⟨?_, (kept _ _ (row.field 24 8 (by decide)) (outside.width op)).trans width, ?_⟩
  · have same := kept.byte ctx.records outside.2.2.1
      (show op.toNat * 32 < 256 * 32 by omega)
    rw [record, eq] at opcode ⊢
    rw [word, BitVec.ofNat_mul] at same
    exact same.trans opcode
  · rw [eq] at hit ⊢
    exact (kept.byte ctx.hits outside.2.2.2 small).trans hit

end BtcLean.Impl.ISA.X86.NewEngine
