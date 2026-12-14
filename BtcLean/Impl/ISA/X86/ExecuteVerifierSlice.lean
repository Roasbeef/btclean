import BtcLean.Impl.ISA.X86.ExecuteParseResult

/-!
  # The signature prefix and locking script on x86-64

  Checked claims:
  * The linked slice operation computes the measured prefix and
    the exact data pointer, length and capacity for the locking script.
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

private def pick := isa_region btcdAMD64ParseBaseSigVerifier 201 34

/-- With no separator, the active script starts at its original data pointer.
The checked prefix uses one fewer byte than the original signature. -/
theorem selectPrefix
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (receiver : r 1 = vm) (room : r 2 = 25) (count : r 7 = 25)
    (sep : r 8 = 0) (data : r 9 = ptr)
    (length : readLE m (sp + 224#64) 8 = len) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 201, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 235 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = vm ∧ t.regs 2 = ptr ∧ t.regs 7 = 25 ∧
      t.regs 11 = 25 ∧ t.regs 6 = len ∧ t.regs 10 = len + -1) := by
  have small := region_mapped code 201 34
  rw [← pick.property] at small
  have fetch : UserSpan p.executable (btcdAMD64ParseBaseSigVerifierBase + 201)
      pick.val.size := ex.field 201 34 (by decide +kernel)
  x86_block small 34
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, room, sep, count, data, length]
  exact ⟨Spend.xSlot read (by decide),
    by dsimp only; decide, _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, receiver,
    BitVec.zero_add ptr, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
