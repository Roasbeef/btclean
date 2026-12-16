import BtcLean.Impl.ISA.X86.ExecuteWireLength

/-!
  # The x86-64 script payload call

  Checked claims:
  * The actual saved address, length and capacity drive the reached SHA method.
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

/-- A nil count error directs the variable writer through its saved
interface. All three slice words are reloaded even for an empty payload. -/
theorem variablePayload {table : Word}
    (mapped : Mapped btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarBytesBufBase btcdAMD64WriteVarBytesBuf.size)
    (read : UserSpan p.readable sp 120)
    (slot : UserSpan p.readable (table + 24) 8)
    (method : readLE m (table + 24) 8 = btcdAMD64ShaWriteBase)
    (push : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (ok : r 0 = 0) (writer : readLE m (sp + 72) 8 = table) :
    CheckedArrives p ⟨btcdAMD64WriteVarBytesBufBase + 61, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + 80) 8 ∧ t.regs 3 = readLE m (sp + 96) 8 ∧
      t.regs 1 = readLE m (sp + 104) 8 ∧ t.regs 7 = readLE m (sp + 112) 8 ∧
      t.mem = storeLE 8 m (sp - 8) (btcdAMD64WriteVarBytesBufBase + 106)) := by
  x86_block mapped
  rw [ok, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, writer, method]
  exact ⟨Spend.xSlot read (by decide), slot, Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    push, by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
