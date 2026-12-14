import BtcLean.Impl.ISA.X86.ExecuteParseBranch

/-!
  # Two linked x86-64 parse failure returns

  Checked claims:
  * The two distinct error blocks load the same actual interface
    from the linked global and restore the caller through its saved link.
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

/-- The parser returns the hash method on success and the two error
interface words on failure, preserving the caller and its whole memory. -/
def ParseRegisters (m : Memory) (sp fs : Word) (r : Nat → Word)
    (ok : Bool) (method : UInt8) (t : State) : Prop :=
  t.pc = btcdAMD64ParseBaseSigVerifierBase + 118 ∧ t.regs 4 = sp + 144 ∧
  t.regs 5 = readLE m (sp + 128) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
  t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
  t.regs 0 = (if ok then method.toBitVec.zeroExtend 64 else 0) ∧
  t.regs 3 = (if ok then 0 else btcdAMD64ErrorStringITabBase) ∧
  t.regs 1 = (if ok then 0 else btcdAMD64ECDSAParseErrorBase)

/-- Failed key and signature parsing both load the two interface words
from their actual addresses and return through the same saved link. -/
theorem parseError {off : Word} (site : off = 376 ∨ off = 398)
    (code : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (read : UserSpan p.readable sp 200) (top : r 4 = sp + 56)
    (ret : readLE m (sp + 136#64) 8 = btcdAMD64ParseBaseSigVerifierBase + 118)
    (first : UserSpan p.readable btcdAMD64ErrECDSAParseBase 8)
    (second : UserSpan p.readable (btcdAMD64ErrECDSAParseBase + 8) 8)
    (tag : readLE m btcdAMD64ErrECDSAParseBase 8 = btcdAMD64ErrorStringITabBase)
    (obj : readLE m (btcdAMD64ErrECDSAParseBase + 8) 8 = btcdAMD64ECDSAParseErrorBase)
    (method : UInt8) :
    RunToRet (some p) ⟨btcdAMD64ParseBaseSigAndPubkeyBase + off, r, f, m, fs⟩
      (ParseRegisters m sp fs r false method) := by
  have access : Need (some p) (fun p => UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size) := Need.some.mpr ex
  unfold ParseRegisters
  rcases site with rfl | rfl
  all_goals
    x86_block code
    simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨first, second, Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by rw [ret]; decide, ret, rfl, rfl, tag, obj⟩

end BtcLean.Impl.ISA.X86.Execute
