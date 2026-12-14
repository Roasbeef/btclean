import BtcLean.Impl.ISA.X86.ExecuteDigestTransfer

/-!
  # The checked return of the x86-64 Hash160 wrapper

  Checked claims:
  * Hash160 copies the twenty returned bytes through its temporary
    into the separate result area of opcodeHash160.
  * The real RET restores the caller stack and the linked continuation.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- Two vector stores populate the 20-byte temporary at +260. -/
theorem stageHash (mapped : Mapped btcdAMD64Hash160Base btcdAMD64Hash160 m)
    (ex : UserSpan p.executable btcdAMD64Hash160Base btcdAMD64Hash160.size)
    (read : UserSpan p.readable sp 448) (write : UserSpan p.writable sp 448)
    (top : r 4 = sp + 168) :
    CheckedArrives p ⟨btcdAMD64Hash160Base + 87, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Hash160Base + 113 ∧ t.regs 4 = sp + 168 ∧ t.regs 2 = sp + 260 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = digestTransfer m (sp + 168) (sp + 260)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (readLE m (sp + 168#64) 8) (safe.storeField 260 8 (by decide))
  have b := a.afterStore 8 (readLE m (sp + 176#64) 8) (safe.storeField 268 8 (by decide))
  x86_block b
  simp (disch := decide) only [zeroAdd, BitVec.reduceAdd, DisjointRead.read_field]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  refine ⟨by dsimp only; decide, _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [digestTransfer, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

variable {bp : Word}

/-- The final stores move all twenty bytes from the temporary
to the opcode handler before the actual POP and RET. -/
theorem leaveHash (mapped : Mapped btcdAMD64Hash160Base btcdAMD64Hash160 m)
    (ex : UserSpan p.executable btcdAMD64Hash160Base btcdAMD64Hash160.size)
    (read : UserSpan p.readable sp 448) (write : UserSpan p.writable sp 448)
    (top : r 4 = sp + 168) (temp : r 2 = sp + 260) (saved : readLE m (sp + 280#64) 8 = bp)
    (link : readLE m (sp + 288#64) 8 = btcdAMD64OpcodeHash160Base + 103) :
    RunToRet (some p) ⟨btcdAMD64Hash160Base + 113, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64OpcodeHash160Base + 103 ∧ t.regs 4 = sp + 296 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = digestTransfer m (sp + 260) (sp + 296)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64Hash160Base btcdAMD64Hash160.size) :=
    Need.some.mpr ex
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, temp, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (readLE m (sp + 260#64) 8) (safe.storeField 296 8 (by decide))
  have b := a.afterStore 8 (readLE m (sp + 268#64) 8) (safe.storeField 304 8 (by decide))
  x86_block b
  simp (disch := decide) only [zeroAdd, temp, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 (readLE m (sp + 264#64) 8) (safe.storeField 300 8 (by decide))
  have d := c.afterStore 8 (readLE m (sp + 272#64) 8) (safe.storeField 308 8 (by decide))
  x86_block d
  simp (disch := decide) only [top, BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field,
    link, saved, digestTransfer]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by decide, trivial, rfl, trivial, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
