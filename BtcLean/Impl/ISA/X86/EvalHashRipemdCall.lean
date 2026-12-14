import BtcLean.Impl.ISA.X86.EvalHashWriteCall

/-!
  # The linked x86-64 RIPEMD-160 constructor call

  EvalScript switches receivers after SHA-256 Finalize.

  Checked claims:
  * The caller passes the receiver at stack offset 1280.
  * The address registers for both digest buffers survive the call.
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

private def ripemdPiece := isa_region coreAMD64EvalScript 9616 15

/-- These instructions follow the SHA-256 Finalize call. -/
def ripemdCode := ripemdPiece.val

/-- The linked caller ends this region at the RIPEMD constructor link. -/
theorem ripemdCode_eq : ripemdCode = region coreAMD64EvalScript 9616 15 := ripemdPiece.property

/-- The next call passes a separate receiver without changing the
intermediate SHA digest address or final digest buffer register. -/
theorem invokeRipemd (mapped : Mapped base ripemdCode m)
    (exec : UserSpan p.executable base ripemdCode.size)
    (rsp : r 4 = sp) (bp : r 5 = sp + 1840)
    (writable : UserSpan p.writable (sp - 8) 8)
    (user : (base + 85472).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 85472 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = sp + 1280#64 ∧ t.regs 3 = sp + 1280#64 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 m (sp - 8) (base + 15)) := by
  x86_block mapped
  simp only [rsp, bp, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨writable, user, _, .refl, rfl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
