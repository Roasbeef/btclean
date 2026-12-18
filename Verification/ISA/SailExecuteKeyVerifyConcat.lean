import SailExecuteKeyVerifyExit

/-!
  # The paired EQUALVERIFY error request

  The failing path calls the runtime with the two string
  fragments read by the verifier.

  Checked claims:
  * The false result selects the actual concatenation entry
    and both mapped input strings.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram below)
open EngineWitness.KeyHash (EqualCode CheckedBit VerifyFields VerifyConcat)
open Execute (verifyMismatch)

set_option maxRecDepth 65536

variable {s out u : State}

/-- The caller takes its two string arguments from the linked
opcode name and message suffix on a paired path. -/
def PairedConcat (u a : State) : Prop :=
  Relation.ReflTransGen (PairedIn ram BooleanImages) u a ∧ VerifyConcat u a ∧
    Span ram.readable (a.regs 11) (a.regs 12).toNat ∧
    Span ram.readable (a.regs 13) (a.regs 14).toNat

/-- The false bit leads to the measured concatenation request.
The name and suffix are both readable in ordinary RAM. -/
theorem concatCall (bit : CheckedBit s out u) (failure : s.regs 10 = 0)
    (code : EqualCode u.mem) (fields : VerifyFields u.mem) :
    ∃ a, PairedConcat u a := by
  obtain ⟨_, pc, top, thread, result, nil, _⟩ := id bit
  obtain ⟨a, run, start, link, sp, g, zero, ptr, len, suffix, width, mem⟩ :=
    verifyMismatch (p := booleanPolicy) code.verify.1 (member_access .verify code.verify.2.1)
      code.concatJump.1 (member_access .concat code.concatJump.2.1)
      top nil (result.trans failure) bit.saved.2.1 fields.1 fields.2.1
      ⟨by decide, below (by decide)⟩ ⟨by decide, below (by decide)⟩
      ⟨by decide, below (by decide)⟩
  rw [← pc] at run
  obtain ⟨trace, path⟩ := booleanStep (booleanLoaded code) run (by rw [start]; decide)
  refine ⟨a, path, ⟨trace, start, link, sp, g.trans thread, mem, zero, ptr, len, suffix, width,
    ?_, ?_, mem.symm ▸ code.concat.1, code.concat.2.1, ?_⟩, ?_, ?_⟩
  · rw [ptr, len]
    exact code.name.2.1
  · rw [suffix, width]
    exact code.suffix.2.1
  · rw [mem, ptr, len, suffix, width]
    exact VerifyMessage.rv64 code.name.1 code.suffix.1
  · rw [ptr, len]
    exact below (by decide)
  rw [suffix, width]
  exact below (by decide)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.concatCall

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
