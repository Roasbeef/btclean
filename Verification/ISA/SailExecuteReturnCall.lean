import SailExecute

/-!
  # Pairing the linked RV64 instructions around a Go conversion

  The conversion remains an explicit runtime response. Both sides of
  the call use the same mapped images, the same responder and its real
  request, including the three readable words of the error.

  Checked claims:
  * The linked prefix reaches the pinned conversion entry in Sail.
  * The response protects the text and the paired suffix reaches the
    original endpoint with that text still mapped.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (errorType)

set_option maxRecDepth 65536

/-- The actual Go error conversion separates two paired traces.
The copied object and link come from the reached call. -/
def PairedConversion (p : Permissions) (images : Word → Array (BitVec 8) → Prop)
    (protect : Word → Prop) (respond : State → Option State)
    (link code ptr len : Word) (start stop : State) : Prop :=
  ∃ call back, Relation.ReflTransGen (PairedIn p images) start call ∧
    call.pc = btcdRV64ConvTBase ∧ Text.Mapped btcdRV64ConvTBase btcdRV64ConvT call.mem ∧
    TextAccess p btcdRV64ConvTBase btcdRV64ConvT.size ∧
    call.regs 1 = link ∧ call.regs 10 = errorType btcdRV64ErrorITab ∧
    Span p.readable (call.regs 11) 24 ∧ Spend.ErrorAt call.mem (call.regs 11) code ptr len ∧
    respond call = some back ∧ Next.Resumes protect call back ∧
    Spend.Copies protect p.readable call.mem back.mem (call.regs 2) (call.regs 11) (back.regs 10) ∧
    Relation.ReflTransGen (PairedIn p images) back stop

/-- Every checked instruction around a reached conversion also
retires in Sail when the responder preserves the certified code. -/
theorem paired_conversion {p : Permissions} {images : Word → Array (BitVec 8) → Prop}
    {protect : Word → Prop} {respond : State → Option State} {link code ptr len : Word}
    {s t : State} (ramOK : UserRAM p) (gap : Gapped images)
    (loaded : Loaded p images s.mem) (safe : ∀ a code, images a code → Span protect a code.size)
    (via : Execute.ViaConversion (withinImages p images) protect respond link code ptr len s t)
    (even : t.pc.toNat % 2 = 0) :
    PairedConversion p images protect respond link code ptr len s t ∧ Loaded p images t.mem := by
  obtain ⟨call, back, path, pc, mapped, ex, ra, ty, arg, fields, reply, abi, copy, tail⟩ := via
  have reached := loaded.after path
  have resumed : Loaded p images back.mem := by
    intro a code member
    obtain ⟨ex, image, cert⟩ := reached a code member
    exact ⟨ex, abi.2.2.2.mapped (safe a code member) image, cert⟩
  have first := paired_segment ramOK gap loaded path (by rw [pc]; decide)
  have last := paired_segment ramOK gap resumed tail even
  refine ⟨⟨call, back, first, pc, mapped, ?_, ra, ty, arg, fields, reply, abi, copy, last⟩,
    resumed.after tail⟩
  refine ⟨ex.1, ex.2.mono ?_⟩
  rintro _ ⟨_, _, _, allowed, _⟩
  exact allowed

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.paired_conversion

end BtcLean.Impl.ISA.RV64.SailCheck
