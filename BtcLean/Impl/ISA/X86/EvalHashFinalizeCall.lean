import BtcLean.Impl.ISA.X86.EvalHashWriteCall

/-!
  # The linked x86-64 call to SHA-256 Finalize

  EvalScript checks the 20-byte result vector before making the
  32-byte intermediate digest on its stack.

  Checked claims:
  * The actual length comparison takes the normal path.
  * The call uses the saved receiver and the caller's intermediate buffer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Hash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base bias sp fs old stack script : Word} {s t : State}

private def finishPiece := isa_region coreAMD64EvalScript 9574 42

/-- These instructions validate the output vector before calling Finalize. -/
def finishCode := finishPiece.val

/-- The linked code begins immediately after the Write call. -/
theorem finishCode_eq : finishCode = region coreAMD64EvalScript 9574 42 := finishPiece.property

/-- The successful length check invokes Finalize on the original
receiver with the caller's 32-byte destination. -/
theorem invokeFinalize {buf : Word} (mapped : Mapped base finishCode m)
    (exec : UserSpan p.executable base finishCode.size)
    (rsp : r 4 = sp) (bp : r 5 = sp + 1840) (saved : r 3 = sp + 1488#64)
    (read : UserSpan p.readable (sp + 960#64) 24)
    (header : Output.Header m (sp + 960#64) buf (buf + 20) (buf + 20))
    (writable : UserSpan p.writable (sp - 8) 8)
    (user : (base + 131114).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 131114 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = sp + 1488#64 ∧ t.regs 6 = sp + 1712#64 ∧
      t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = buf ∧ t.regs 14 = sp + 1712#64 ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 m (sp - 8) (base + 42)) := by
  have ptr := header.1
  have bound := header.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at bound
  have first : UserSpan p.readable (sp + 960#64) 8 := by simpa using read.field 0 8 (by decide)
  have last := read.field 8 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at last
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd,
    show (1840 : Word) + -880 = 960#64 by rfl,
    show (1840 : Word) + -872 = 968#64 by rfl, ptr, bound]
  rw [show buf + 20 - buf = 20 by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
  refine ⟨first, last, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [bp, rsp, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨writable, user, _, .refl, rfl, rfl, rfl, saved, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
