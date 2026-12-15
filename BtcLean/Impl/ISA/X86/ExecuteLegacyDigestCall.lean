import BtcLean.Impl.ISA.X86.ExecuteRemovalReturn

/-!
  # The x86-64 call to the linked legacy signature hasher

  Checked claims:
  * After removal the verifier forwards that slice, reloads the
    hash method, transaction and index and saves the +101 link.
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

/-- The linked caller passes the actual result slice unchanged.
The receiver supplies the full method and the transaction's input index. -/
theorem callLegacyDigest
    (mapped : Mapped btcdAMD64BaseSigVerifierVerifyBase btcdAMD64BaseSigVerifierVerify m)
    (ex : UserSpan p.executable btcdAMD64BaseSigVerifierVerifyBase
      btcdAMD64BaseSigVerifierVerify.size)
    (write : UserSpan p.writable sp 8) (read : UserSpan p.readable sp 184)
    (receiver : UserSpan p.readable ptr 108) (engine : UserSpan p.readable vm 80)
    (arg : readLE m (sp + 176#64) 8 = ptr) (addr : readLE m ptr 8 = vm)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64BaseSigVerifierVerifyBase + 69, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = ((readLE m (ptr + 104) 4).truncate 32).zeroExtend 64 ∧
      t.regs 6 = vm + 8 ∧ t.regs 8 = readLE m (vm + 72) 8 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 m sp (btcdAMD64BaseSigVerifierVerifyBase + 101)) := by
  have add (x : Word) : x + 0 = x := BitVec.add_zero _
  x86_block mapped
  simp only [zeroAdd, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, add, BitVec.add_zero, arg, addr]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot receiver (by decide),
    by simpa using receiver.field 0 8 (by decide), Spend.xSlot engine (by decide),
    write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
