import BtcLean.Impl.ISA.RV64.ExecuteWireDeferBack

/-!
  # The RV64 hash callback supplies its method

  Checked claims:
  * A nil return permits the four-byte method copy and reloads both writer words.
  * The measured little-endian writer and UInt32 interface reach the checked trampoline.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The callback passes the original writer, little-endian order and
the address of the signing method to BinaryWrite through its trampoline. -/
theorem wireTagCall
    (mapped : Mapped btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc m)
    (ex : TextAccess p btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (safe : DisjointRead sp 88 btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (jump : Mapped btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteTrampoline m)
    (jumpEx : TextAccess p btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteTrampoline.size)
    (gap : DisjointRead sp 88 btcdRV64BinaryWriteTrampolineBase btcdRV64BinaryWriteTrampoline.size)
    (read : Span p.readable sp 88) (write : Span p.writable sp 88)
    (aligned : sp.toNat % 8 = 0) (top : r 2 = sp) (ok : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashFuncBase + 60, r, m⟩ (fun t =>
      t.pc = btcdRV64BinaryWriteBase ∧ t.regs 1 = btcdRV64CalcSignatureHashFuncBase + 104 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = readLE m (sp + 72) 8 ∧ t.regs 11 = readLE m (sp + 80) 8 ∧
      t.regs 12 = btcdRV64LittleEndianITabBase ∧ t.regs 13 = btcdRV64ZeroBase ∧
      t.regs 14 = btcdRV64Uint32TypeBase ∧ t.regs 15 = sp + 60 ∧
      t.mem = storeLE 4 m (sp + 60) (readLE m (sp + 56) 4)) := by
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  simp only [top, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 4 (readLE m (sp + 56) 4) (safe.storeField 60 4 (by decide))
  rv_block saved
  simp (disch := decide) only [top, BitVec.reduceAdd, DisjointRead.read_field]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  have stub := jump.afterStore 4 (readLE m (sp + 56) 4) (gap.storeField 60 4 (by decide))
  rv_block stub
  exact ⟨_, .refl, rfl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
