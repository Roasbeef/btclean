import BtcLean.Impl.ISA.X86.ExecuteWireWordRead

/-!
  # The two x86-64 four-byte input writes

  Checked claims:
  * The same method slot and actual buffer reach the SHA writer in both helpers.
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

/-- The checked argument setup preserves the low four-byte source
and the measured capacity, then calls the SHA writer with length four. -/
theorem wireWordCall (seq : Bool) {table : Word}
    (mapped : Mapped (wireWordBase seq) (wireWordImage seq) m)
    (ex : UserSpan p.executable (wireWordBase seq) (wireWordImage seq).size)
    (read : UserSpan p.readable sp (if seq then 144 else 104))
    (slot : UserSpan p.readable (table + 24) 8)
    (method : readLE m (table + 24) 8 = btcdAMD64ShaWriteBase)
    (push : UserSpan p.writable (sp - 8) 8) (top : r 4 = sp)
    (address : readLE m (sp + if seq then 88 else 48) 8 = table) :
    CheckedArrives p ⟨wireWordBase seq + (if seq then 169 else 97), r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaWriteBase ∧ t.regs 2 = btcdAMD64ShaWriteBase ∧
      t.regs 4 = sp - 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE m (sp + if seq then 96 else 56) 8 ∧
      t.regs 3 = r 3 ∧ t.regs 1 = 4 ∧ t.regs 7 = r 7 ∧
      t.mem = storeLE 8 m (sp - 8) (wireWordLink seq)) := by
  cases seq <;>
    simp only [wireWordLink, wireWordBase, wireWordImage, Bool.false_eq_true, ↓reduceIte] at *
  all_goals
    x86_block mapped
    simp only [zeroAdd, top, address, method]
    exact ⟨Spend.xSlot read (by decide), slot, Spend.xSlot read (by decide), push,
      by dsimp only; decide, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
