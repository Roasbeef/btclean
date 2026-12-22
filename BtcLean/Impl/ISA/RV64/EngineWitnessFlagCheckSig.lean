import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEqual

/-!
  # The flagged RV64 match reaches the linked CHECKSIG handler

  On a matching digest the verification helper returns nil. Step
  advances the tokenizer to the last locking opcode and the checked
  dispatch preserves both original scriptSig items and the caller.

  Checked claims:
  * The locking script retains its zero code separator.
  * The final opcode incurs the fourth charge and enters opcodeCheckSig.
  * Its linked code, guard and constructor fields remain available.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s z a b c d e : State} {flags : Script.Flags}

/-- The comparison returns to Step and reaches the loaded CHECKSIG
entry with the original two items and all fixed fields intact. -/
structure ReachedCheckSig (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (s z : State)
    (left right : Memory) (final : State) : Prop where
  /-- The successful verification returns through both linked epilogues. -/
  path : ∃ a b c d e y result out, ComparedHash m flags i sig hash signature key s z a b c d e ∧
    VerifiedEqual m sig hash signature key b c d e y left right ∧ EqualReturns y result ∧
    CheckReadyFrom m (registers flags i (Script.payToPubKeyHashScript hash))
      sig hash signature key result out ∧
    CheckSigCallFrom m (registers flags i (Script.payToPubKeyHashScript hash))
      sig hash signature key out final
  /-- The linked dispatch made the charged call to the actual handler. -/
  entry : final.pc = btcdRV64OpcodeCheckSigBase ∧
    final.regs 1 = btcdRV64DispatchOpcodeBase + 2760 ∧ readLE final.mem (window 0 + 376) 8 = 4
  /-- The executable handler and pop helper retain their code and guard. -/
  loaded : CheckSigCode final.mem
  /-- The fixed constructor fields survive the new Step and dispatch. -/
  fixed : LockFields (window 0) (window 1) s.mem final.mem
  /-- The code separator still has the value set at script entry. -/
  reset : readLE final.mem (window 0 + 168) 8 = 0
  /-- All live caller memory outside the allocated frame remains intact. -/
  kept : Core.Heap.Preserved live old 296 m final.mem

/-- Equality reaches the loaded CHECKSIG call with both stack operands
before any signature encoding or verification result is supplied. -/
theorem ComparedHash.checkSig (test : ComparedHash m flags i sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) (left right : Memory) :
    ∃ final, ReachedCheckSig m flags i sig hash signature key s z left right final := by
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have env := (DigestLayout.setupIn ok).1
  have image := DigestLayout.imageIn ok
  obtain ⟨y, result, done, back, fixed⟩ := test.leave ok left right
  obtain ⟨out, ready, stored⟩ :=
    back.advanceStoreFrom done same test.call env images image ctx size
  obtain ⟨final, call⟩ := ready.dispatch rfl (ready.nextByte ctx size) env images image ctx
    (DigestLayout.reloadIn ok 26 rfl (text 24 rfl (by decide +kernel)))
    (DigestLayout.reloadIn ok 37 rfl (text 30 rfl (by decide +kernel))) size
  refine ⟨final, ⟨a, b, c, d, e, y, result, out, test, done, back, ready, call⟩,
    ⟨call.2.2.1, call.2.2.2.1, call.2.2.2.2.1⟩, call.loadedIn ok, ?_, ?_, call.2.1.2.2.kept⟩
  · obtain ⟨_, path, _, mem⟩ := call.2.1.1
    exact chargeFields fixed path stored mem
  obtain ⟨_, path, _, mem⟩ := call.2.1.1
  refine (chargeRead path stored mem _ _ (.inr ⟨rfl, rfl⟩)).trans ?_
  rw [back.2.2.2.2.1]
  have slot : FixedRead (window 0) (window 1) (window 0 + 168) 8 := .inr ⟨rfl, rfl⟩
  exact (done.higher _ _ (fixedSpan slot) (separate (by decide) (by decide) (by decide))
    slot.away.2.2.1).trans test.reset

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
