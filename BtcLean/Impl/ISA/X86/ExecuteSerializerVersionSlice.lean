import BtcLean.Impl.ISA.X86.ExecuteSerializerVersionArgs

/-!
  # The writer interface and scratch slice

  Checked claims:
  * Five checked stores preserve the arguments needed by the
    first dynamic writer call.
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

/-- The capture rewrites both interface words and all three
slice words with their actual values. -/
def versionSlice (m : Memory) (sp table obj ptr : Word) : Memory :=
  let m₁ := storeLE 8 m (sp + 160) ptr
  let m₂ := storeLE 8 (storeLE 8 m₁ (sp + 144) obj) (sp + 136) table
  storeLE 8 (storeLE 8 m₂ (sp + 176) 8) (sp + 168) 8

/-- The receiver, writer and both slice bounds remain in their
registers after the five measured saves. -/
theorem serializerVersionSlice
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (write : UserSpan p.writable sp 184)
    (top : r 4 = sp) (len : r 9 = 8) (cap : r 10 = 8) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 74, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 114 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = versionSlice m sp (r 3) (r 1) (r 8)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have ptr := mapped.afterStore 8 (r 8) (safe.storeField 160 8 (by decide))
  x86_block ptr
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have obj := ptr.afterStore 8 (r 1) (safe.storeField 144 8 (by decide))
  x86_block obj
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have table := obj.afterStore 8 (r 3) (safe.storeField 136 8 (by decide))
  x86_block table
  simp only [top, zeroAdd, cap]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have room := table.afterStore 8 8 (safe.storeField 176 8 (by decide))
  x86_block room
  simp only [top, zeroAdd, len]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
