import BtcLean.Impl.ISA.X86.EvalHashRipemdCall

/-!
  # The x86-64 RIPEMD-160 method arguments

  The writer receives a constant 32-byte length. Its return
  value supplies the receiver for the next method.

  Checked claims:
  * Both calls push the expected links and select the actual buffers.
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

private def writePart := isa_region coreAMD64EvalScript 9631 16

/-- The linked instructions load the SHA digest arguments. -/
def ripemdWriteCode := writePart.val

/-- The writer's call ends immediately before its continuation. -/
theorem ripemdWriteCode_eq : ripemdWriteCode = region coreAMD64EvalScript 9631 16 :=
  writePart.property

private def finalPart := isa_region coreAMD64EvalScript 9647 11

/-- The linked instructions select a heap destination for Finalize. -/
def ripemdFinishCode := finalPart.val

/-- The Finalize region covers the call and argument setup. -/
theorem ripemdFinishCode_eq : ripemdFinishCode = region coreAMD64EvalScript 9647 11 :=
  finalPart.property

/-- The writer receives the initialized receiver and the full 32-byte
digest through the RBX and R14 values retained by the constructor. -/
theorem invokeRipemdWrite (mapped : Mapped base ripemdWriteCode m)
    (exec : UserSpan p.executable base ripemdWriteCode.size)
    (rsp : r 4 = sp) (writable : UserSpan p.writable (sp - 8) 8)
    (user : (base + 85537).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 85537 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = r 3 ∧ t.regs 6 = r 14 ∧ t.regs 2 = 32 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 m (sp - 8) (base + 16)) := by
  x86_block mapped
  simp only [rsp, BitVec.reduceAdd]
  exact ⟨writable, user, _, .refl, by repeat' constructor⟩

/-- Finalize receives the address returned in RAX by Write and the
separate 20-byte allocation held in R13. -/
theorem invokeRipemdFinish (mapped : Mapped base ripemdFinishCode m)
    (exec : UserSpan p.executable base ripemdFinishCode.size)
    (rsp : r 4 = sp) (writable : UserSpan p.writable (sp - 8) 8)
    (user : (base + 86033).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 86033 ∧ t.fsBase = fs ∧ t.regs 4 = sp - 8 ∧
      t.regs 7 = r 0 ∧ t.regs 6 = r 13 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 48 = r 48 ∧
      t.mem = storeLE 8 m (sp - 8) (base + 11)) := by
  x86_block mapped
  simp only [rsp, BitVec.reduceAdd]
  exact ⟨writable, user, _, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Hash
