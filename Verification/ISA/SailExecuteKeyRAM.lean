import SailExecuteDupPath
import BtcLean.Impl.ISA.RV64.EngineWitnessDigestStart

/-!
  # The selected btcd P2PKH transaction under ordinary RV64 RAM

  Use the installed digest layout so that the surrounding transaction
  bytes are the actual caller’s. The constructor reads the two slices
  and the 256 opcode records below the interrupt controller.

  Checked claims:
  * The selected input index and both parser calls have ordinary
    RAM access, including the original allocation and conversion replies.
  * DupN is mapped at the measured helper address.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live respond)
open EngineWitness.Split (regs)
open PushFixture (ram ordinary below)
open Spend (PushSequence keyHashLength keyHashParses)
open EngineWitness (Segment)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The selected slot and the scriptSig header are both readable
in ordinary RAM in any memory carrying the installed layout. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21)
    (ok : EngineWitness.Segment.Installed m (EngineWitness.DigestLayout.parts i count sig pk)) :
    Spend.Entry (DataAccess ram.readable) m old (regs i pk 13) (regs i pk 14)
      i count sig.length :=
  Spend.SplitFixture.entryIn valid fit ok (fun _ align hi => ⟨align, below hi⟩)

/-- The two unlocking pushes and the locking program use the real
constructor and script-switch services in the same installed memory. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    let pk := Script.payToPubKeyHashScript h
    Execute.SplitPushEntry ram live respond m (regs i pk) old 0x5000
      (entry valid fit ok) sig pk := by
  intro pk
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound : pk.length ≤ 10000 := (keyHashLength size).le.trans (by decide)
  obtain ⟨env, support⟩ := EngineWitness.DigestLayout.setupIn ok
  apply SplitFixture.toRAM (src := EngineWitness.DigestLayout.entryIn ok valid fit)
    small bound _ rfl rfl rfl
  refine ⟨rfl, env, rfl, rfl, EngineWitness.objects, EngineWitness.apart,
    EngineWitness.stackClear, EngineWitness.DigestLayout.imageIn ok, ?_, ?_, rfl, support,
    EngineWitness.stackAllocations, EngineWitness.transaction,
    show (0x5000 : Word) &&& ~~~1 = 0x5000 by decide, ?_,
    EngineWitness.DigestLayout.codeIn ok 26 rfl (by decide +kernel),
    EngineWitness.DigestLayout.codeIn ok 37 rfl (by decide +kernel),
    EngineWitness.readable (by decide), ?_, ?_, by decide, EngineWitness.Split.callsAt⟩
  · exact EngineWitness.Split.parsed (data := 0xc000) (by decide) (by decide)
      (Spend.SplitFixture.unlockingIn ok) unlock.parses small
  · exact EngineWitness.Split.parsed (data := 0x9000) (by decide) (by decide)
      (Spend.SplitFixture.lockingIn ok) (keyHashParses size) bound
  · exact ⟨EngineWitness.DigestLayout.codeIn ok 29 rfl (by decide +kernel),
      EngineWitness.DigestLayout.codeIn ok 30 rfl (by decide +kernel),
      EngineWitness.DigestLayout.codeIn ok 28 rfl (by decide +kernel)⟩
  · exact ⟨EngineWitness.DigestLayout.codeIn ok 42 rfl (by decide +kernel),
      EngineWitness.DigestLayout.codeIn ok 18 rfl (by decide +kernel),
      EngineWitness.DigestLayout.codeIn ok 11 rfl (by decide +kernel),
      EngineWitness.DigestLayout.reloadIn ok 55 rfl
        (EngineWitness.descriptor 43 rfl (by decide +kernel))⟩
  exact ⟨EngineWitness.DigestLayout.codeIn ok 27 rfl (by decide +kernel),
    EngineWitness.DigestLayout.codeIn ok 40 rfl (by decide +kernel),
    EngineWitness.DigestLayout.codeIn ok 41 rfl (by decide +kernel)⟩

/-- The measured DupN helper remains mapped and executable under
the same restricted data policy. -/
theorem helper (ok : Segment.Installed m (EngineWitness.DigestLayout.parts i count sig pk)) :
    NewEngine.Loaded live old m btcdRV64DupNBase btcdRV64DupN
      (TextAccess ram btcdRV64DupNBase btcdRV64DupN.size) :=
  EngineWitness.DigestLayout.codeIn ok 43 rfl (by decide +kernel)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.machine
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.helper

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
