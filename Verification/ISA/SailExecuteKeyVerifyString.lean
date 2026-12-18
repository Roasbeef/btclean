import SailExecuteKeyVerifyConcat

/-!
  # The concatenation service in ordinary RAM

  The two permitted spill words and the full private stack are
  separate from the returned string.

  Checked claims:
  * Every scratch assignment has a response.
  * The actual string and each service write fit ordinary RAM.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (prior)
open PushFixture (ram)
open EngineWitness.KeyHash (StringData StringReturned verifyScratch serviceSlots verifyParts
  SpillReply)
open Tokenizer (MadeString)

set_option maxRecDepth 65536

variable {u a b : State} {stringScratch : Memory}

/-- The actual runtime reply stores the error string in ordinary
RAM and confines the service writes to accessible storage. -/
def StringResponse (stringScratch : Memory) (u a b : State) : Prop :=
  ∃ z, StringData u a z ∧ SpillReply stringScratch z b 16 32 (a.regs 11) (a.regs 13) ∧
    MadeString (prior 6) ram.readable a.mem z.mem (verifyParts a) (EngineWitness.window 6) 21 ∧
    Span ram.writable (EngineWitness.window 6) 21 ∧
    Span ram.writable 0x7000 verifyScratch ∧ Span ram.writable serviceSlots 32

/-- Each scratch choice admits a reply to the measured request
through the original runtime contract. -/
theorem PairedConcat.reply (call : PairedConcat u a) (stringScratch : Memory) :
    ∃ b, StringReturned stringScratch u a b :=
  call.2.1.reply stringScratch

/-- Every admitted reply has a fresh twenty-one-byte allocation,
two argument spills and an accessible private stack. -/
theorem stringResponse (reply : StringReturned stringScratch u a b) :
    StringResponse stringScratch u a b := by
  obtain ⟨z, data, spill⟩ := reply
  obtain ⟨_, _, _, _, _, _, _, _, made, _⟩ := id data
  exact ⟨z, data, spill, ⟨⟨made.1.1,
    heapRead (by decide) (by decide), made.1.2.2⟩, made.2⟩,
    heapWrite (by decide) (by decide), spill.write, spill.slots⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.PairedConcat.reply
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.stringResponse

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
