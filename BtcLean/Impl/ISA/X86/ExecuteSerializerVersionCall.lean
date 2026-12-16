import BtcLean.Impl.ISA.X86.ExecuteSerializerVersionBytes

/-!
  # The version write enters SHA-256

  Checked claims:
  * The actual method read and register-indirect call supply
    the receiver, scratch, count four and remaining capacity.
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

/-- The first writer dispatch reloads its target from the live table
after the version store. The real return word is +139. -/
theorem serializerVersionCall
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable (r 3 + 24) 8)
    (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (method : readLE m (r 3 + 24) 8 = btcdAMD64ShaWriteBase) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 119, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 4 = sp - 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 1 ∧ t.regs 3 = r 8 ∧ t.regs 1 = 4 ∧ t.regs 7 = r 10 ∧
      t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64TxEncodeBodyBase + 139)) := by
  x86_block mapped
  simp only [zeroAdd, top, method]
  exact ⟨read, write, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
