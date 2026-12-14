import BtcLean.Impl.ISA.RV64.ExecuteRipemdBytes

/-!
  # The RV64 opcode handler fills its allocation

  The preceding return deposited the hash in the twenty bytes
  above the link. The handler recovers its saved allocation pointer
  before copying those bytes.

  Checked claims:
  * The actual handler transfers its result to the saved destination.
  * The loaded object pointer and both caller registers survive.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra : Word} {s : State}



variable {ptr : Word}

/-- The handler copies exactly the twenty bytes from SP +8 to the
object whose address it recovers from SP +104. -/
theorem fillHashObject (mapped : Mapped btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160 m)
    (ex : TextAccess p btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (safe : DisjointRead ptr 20 btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)
    (read : Span p.readable (sp + 8) 20) (write : Span p.writable ptr 20)
    (gap : DisjointRead ptr 20 (sp + 8) 20) (top : r 2 = sp)
    (slot : DataAccess p.readable (sp + 104) 8) (saved : readLE m (sp + 104) 8 = ptr) :
    CheckedArrives p ⟨btcdRV64OpcodeHash160Base + 94, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeHash160Base + 260 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = ptr ∧ t.regs 7 = sp + 8 ∧ Prefix m t.mem (sp + 8) ptr 20 20) := by
  have initial : Prefix m m (sp + 8) ptr 20 0 := Core.Copy.start
  rv_block mapped
  rw [top, saved]
  refine ⟨slot, ?_⟩
  generalize fromStack : sp + 8 = src at *
  rw [← BitVec.add_zero src, ← BitVec.add_zero ptr]
  apply transferByte mapped safe read write gap initial (by decide) (by decide)
  intro mem image copied
  simp only [BitVec.add_zero]
  iterate 9
    rv_block image
    apply transferByte mapped safe read write gap copied (by decide) (by decide)
    intro mem image copied
  as_aux_lemma =>
    iterate 10
      rv_block image
      apply transferByte mapped safe read write gap copied (by decide) (by decide)
      intro mem image copied
    exact ⟨_, .refl, rfl, top, rfl, rfl, rfl, copied⟩

end BtcLean.Impl.ISA.RV64.Execute
