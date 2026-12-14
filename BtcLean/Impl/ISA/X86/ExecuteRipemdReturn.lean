import BtcLean.Impl.ISA.X86.ExecuteDigestTransfer
import BtcLean.Impl.ISA.X86.ExecuteRipemdSum

/-!
  # The checked return of the x86-64 RIPEMD-160 wrapper

  Checked claims:
  * The wrapper copies the twenty bytes produced by Sum.
  * The checked RET restores the caller frame and resumes Hash160
    at the link pushed by the earlier CALL.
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

variable {bp : Word}

/-- The overlapping stores move the twenty-byte Sum output
to Hash160's return area before the actual POP and RET. -/
theorem leaveRipemd (mapped : Mapped btcdAMD64Ripemd160Base btcdAMD64Ripemd160 m)
    (ex : UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size)
    (read : UserSpan p.readable sp 204) (write : UserSpan p.writable sp 204)
    (top : r 4 = sp + 8) (saved : readLE m (sp + 168#64) 8 = bp)
    (link : readLE m (sp + 176#64) 8 = btcdAMD64Hash160Base + 87) :
    RunToRet (some p) ⟨btcdAMD64Ripemd160Base + 187, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Hash160Base + 87 ∧ t.regs 4 = sp + 184 ∧ t.regs 5 = bp ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = digestTransfer m (sp + 44) (sp + 184)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64Ripemd160Base btcdAMD64Ripemd160.size) :=
    Need.some.mpr ex
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (readLE m (sp + 44#64) 8) (safe.storeField 184 8 (by decide))
  have b := a.afterStore 8 (readLE m (sp + 52#64) 8) (safe.storeField 192 8 (by decide))
  x86_block b
  simp (disch := decide) only [zeroAdd, BitVec.reduceAdd, DisjointRead.read_field]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 (readLE m (sp + 48#64) 8) (safe.storeField 188 8 (by decide))
  have d := c.afterStore 8 (readLE m (sp + 56#64) 8) (safe.storeField 196 8 (by decide))
  x86_block d
  simp (disch := decide) only [top, BitVec.add_assoc, BitVec.reduceAdd, DisjointRead.read_field,
    link, saved, digestTransfer]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by decide, trivial, rfl, trivial, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
