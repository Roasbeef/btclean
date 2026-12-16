import BtcLean.Impl.ISA.X86.ExecuteSerializerStartVersion

/-!
  # The capacity test before serialization

  Checked claims:
  * The actual eight-byte capacity permits a four-byte write.
    The receiver and two format words are saved.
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

/-- The transaction pointer and both format fields occupy their
original argument slots. -/
def versionArgs (m : Memory) (sp body : Word) : Memory :=
  storeLE 4 (storeLE 4 (storeLE 8 m (sp + 128) body) (sp + 152) 0) (sp + 156) 1

/-- The measured capacity permits the stores of the three
arguments after the unsigned bound check. -/
theorem serializerVersionArgs
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (write : UserSpan p.writable sp 184)
    (top : r 4 = sp) (proto : r 7 = 0) (mode : r 6 = 1) (cap : r 10 = 8) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 42, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 74 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = versionArgs m sp (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  rw [cap]
  erw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have tx := mapped.afterStore 8 (r 0) (safe.storeField 128 8 (by decide))
  x86_block tx
  simp only [zeroAdd, top, proto]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have ver := tx.afterStore 4 0 (safe.storeField 152 4 (by decide))
  x86_block ver
  simp only [zeroAdd, top, mode]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
