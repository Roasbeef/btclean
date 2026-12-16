import SailExecuteKeyRipemdExit

/-!
  # Paired returns to Hash160 and its opcode handler

  Use the measured saved links and the actual Sum result. The
  RIPEMD-160 wrapper and the Hash160 wrapper each have their own
  return proof on precisely the state seen by the original caller.

  Checked claims:
  * Both copies preserve the twenty result bytes.
  * Both actual return instructions retire in Sail.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live permissions separate)
open PushFixture (ram below)
open EngineWitness.KeyHash (SumAt AfterSum HashLinks AfterRipemd AfterHash)

set_option maxRecDepth 65536

variable {m : Memory} {sig : List UInt8} {signature key : Script.Token} {s u v out a : State}

/-- The RIPEMD-160 wrapper copies all twenty returned bytes into
its caller's output area, then returns to the actual Hash160 link. -/
theorem ripemdReturn (sum : AfterSum m sig signature key u s out)
    (ready : SumAt m sig signature key u v s) (links : HashLinks out.mem) :
    ∃ a, AfterRipemd m sig signature key out a ∧
      PairedReturn ram btcdRV64Ripemd160Base btcdRV64Ripemd160 out (· = a) := by
  have code := sum.held.code.wrapper
  obtain ⟨before, post, run, ret, jump, pc, stack, g, frame, bytes⟩ :=
    Execute.returnRipemd (p := ripemdText) (s := out) code.1 (restricted code.2.1)
      (EngineWitness.outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (below (by decide)) (EngineWitness.writable (by decide) (by decide))
      sum.pc sum.top sum.held.saved (by decide) ⟨by decide, below (by decide)⟩
  obtain ⟨checked, paired⟩ := returnPair (s := out) (t := post) ripemdFetches code.2.1 code.1
    ⟨before, post, run, ret, jump, rfl⟩
  refine ⟨post, ⟨checked, pc, stack, g.trans sum.thread,
    ?_, ?_, ?_, links.below frame (by decide),
    sum.held.data.afterStack (by decide) (by decide) frame, frame⟩, paired⟩
  · intro j hj
    have digest := sum.digest j hj
    rw [ready.1.dest] at digest
    rw [stack]
    exact (bytes j (hj.trans_le (Ripemd160.ripemd160_length _).le)).trans digest
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans sum.held.outer
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans sum.held.result

/-- Hash160 copies the same twenty bytes to the opcode handler's
stack result and returns to the link saved by that handler. -/
theorem hashReturn (before : AfterRipemd m sig signature key out a)
    (image : NewEngine.Loaded live old m btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160
      (TextAccess permissions btcdRV64OpcodeHash160Base btcdRV64OpcodeHash160.size)) :
    ∃ b, AfterHash m sig signature key a b ∧
      PairedReturn ram btcdRV64Hash160Base btcdRV64Hash160 a (· = b) := by
  have code := before.data.caller
  obtain ⟨last, post, run, ret, jump, pc, stack, g, mid, first, final⟩ :=
    Execute.returnHash (p := hashText) (s := a) code.1 (restricted code.2.1)
      (EngineWitness.outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (EngineWitness.outside (by decide) (by decide) code.2.2.1 code.2.2.2)
      (below (by decide)) (EngineWitness.writable (by decide) (by decide))
      before.pc before.top before.saved (by decide) ⟨by decide, below (by decide)⟩
  have temp := before.data.afterStack (by decide) (by decide) first.1
  have held := temp.afterStack (by decide) (by decide) final.1
  have saved := before.links.below first.1 (by decide)
  obtain ⟨checked, paired⟩ := returnPair (s := a) (t := post) hashFetches code.2.1 code.1
    ⟨last, post, run, ret, jump, rfl⟩
  refine ⟨post, ⟨checked, pc, stack, g.trans before.thread,
    ?_, ?_, ?_, held, image.after held.kept, ?_⟩, paired⟩
  · intro j hj
    have digest := before.digest j hj
    rw [before.top] at digest
    rw [stack]
    have bound := hj.trans_le (Hash160.hash160_length _).le
    exact (final.2 j bound).trans ((first.2 j bound).trans digest)
  · have keep := (first.1 _ _ (separate (by decide) (by decide) (by decide))).trans before.result
    exact (final.1 _ _ (separate (by decide) (by decide) (by decide))).trans keep
  · apply saved.after final.1
    all_goals exact separate (by decide) (by decide) (by decide)
  intro x k gap
  exact (final.1 _ _ (gap.storeField 144 20 (by decide))).trans
    (first.1 _ _ (gap.storeField 116 20 (by decide)))

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ripemdReturn
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.hashReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
