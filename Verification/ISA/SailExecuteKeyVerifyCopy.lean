import SailExecuteKeyVerifyBox

/-!
  # The paired conversion response in ordinary RAM

  Use the reached call and the service's actual response. Keep both
  argument spills and the full private scratch area.

  Checked claims:
  * The runtime admits a reply for every scratch.
  * Each such reply copies all three words to an accessible object.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (respond prior permissions conversion)
open PushFixture (ram)
open EngineWitness.KeyHash (ErrorData ErrorReply verifyScratch serviceSlots SpillReply)
open Spend (Copies)

set_option maxRecDepth 65536

variable {b c back : State} {boxScratch : Memory}

/-- A paired conversion copies the three original source words
in ordinary RAM and permits both the spills and private stack. -/
def BoxResponse (boxScratch : Memory) (b c back : State) : Prop :=
  ∃ z, ErrorData b c z ∧ SpillReply boxScratch z back 8 16 (c.regs 10) (c.regs 11) ∧
    respond c = some z ∧ Next.Resumes (prior 5) c z ∧
    Copies (prior 5) ram.readable c.mem z.mem (c.regs 2) (c.regs 11) (z.regs 10) ∧
    Span ram.writable (z.regs 10) 24 ∧
    Span ram.writable 0x7000 verifyScratch ∧ Span ram.writable serviceSlots 32

/-- Each scratch choice admits a conversion service reply to the
reached call using the linked runtime. -/
theorem PairedBox.reply (call : PairedBox b c) (boxScratch : Memory) :
    ∃ back, ErrorReply boxScratch b c back :=
  call.2.1.reply boxScratch

/-- Every admitted service reply copies the caller's same error
object to the returned address, with accessible memory effects. -/
theorem boxResponse (call : PairedBox b c) (reply : ErrorReply boxScratch b c back) :
    BoxResponse boxScratch b c back := by
  obtain ⟨z, data, spill⟩ := reply
  obtain ⟨box, answer, _, _, _, _, obj, _⟩ := id data
  obtain ⟨path, pc, _, _, _, desc, ptr, _, _, code, _⟩ := id box
  have read : Span permissions.readable (c.regs 11) 24 :=
    call.2.2.1.mono within.2.1
  obtain ⟨w, result, resumed, copied⟩ := conversion b c path pc code.conv.1 desc read
  have eq := Option.some.inj (result.symm.trans answer)
  subst w
  refine ⟨z, data, spill, answer, resumed, ⟨⟨copied.1.1, ?_, copied.1.2.2⟩, copied.2⟩,
    ?_, spill.write, spill.slots⟩
  · rw [obj]
    exact heapRead (by decide) (by decide)
  rw [obj]
  exact heapWrite (by decide) (by decide)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.PairedBox.reply
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.boxResponse

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
