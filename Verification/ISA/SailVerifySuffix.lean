import SailVerifyFullTruncated
import BtcLean.Impl.ISA.RV64.VerifyFullSuffix

/-!
  # Sail retirement across a failed RV64 unlocking suffix

  A complete push prefix can use the concrete allocation and copy
  services. The failed read itself and the branch from the first
  interpreter return to the main destructor use only client instructions.

  Checked claims:
  * Sail reaches the same failed read, opcode slot and dispatch result.
  * Both linked returns retire with the checked stack, error and caller state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.FullSuffix

open BtcLean.Impl.Btcd.RiscV
open SpendImages EvalImages
open BtcLean.Script (Flags Token)
open VerifyWitness (sp fill)
open VerifySequencePool (permissions Images respond)
open VerifySequenceFixture (live)
open VerifySplitFixture.Flagged (initial registers)
open CoreSequence (PairedPath PairedRun checked paired finish reached release fills)
open private CoreSequence.within from SailVerifySequencePath
open private CoreSequence.destroy from SailVerifySequenceReturn

set_option maxRecDepth 65536

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {flags : Flags} {out : State}

/-- Starting with the selected input and both actual scripts, Sail
retires the failed token read and the branch to main cleanup without
any service calls in those two segments. The interpreter and verifier
returns agree on their exact final states. -/
def Paired (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (out : State) : Prop :=
  let r := registers flags
  let sig := input.scriptSig.code.val
  let base := initial (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty []
    coin.output.scriptPubKey.code.val
  let start : State := ⟨coreRV64VerifyScriptBase, r, Core.FullUnlock.install base sig⟩
  ∃ s array count items last failed t main,
    Memset.Via permissions fill respond [sp + 217, sp + 258] start s ∧
    PairedPath start s ∧ Verify.EvalCall coreRV64VerifyScriptBase sp 0x6028 r 224 (r 10) 216 s ∧
    PairedPath s last ∧ last.pc = coreRV64EvalScriptBase + 372 ∧
    Relation.ReflTransGen (PairedIn permissions Images) last failed ∧
    failed.pc = coreRV64EvalScriptBase + 400 ∧ failed.regs 10 = 0 ∧
    readLE failed.mem (Verify.child sp + 204) 4 = 0xff ∧ PairedRun failed (· = t) ∧
    items.map Prod.snd = (Token.readAll sig).map Token.data ∧
    Eval.Payload.Suffix.Failed permissions live s.regs (Verify.child sp) array count items s.mem t ∧
    Relation.ReflTransGen (PairedIn permissions Images) t main ∧
    main.pc = coreRV64VerifyScriptBase + 424 ∧ PairedRun main (· = out)

/-- Every checked return for this input lifts to the same final state
using Sail retirement at both returns and the deterministic service replies. -/
theorem liftRun (short : input.scriptSig.code.val.length ≤ 10000)
    (small : coin.output.scriptPubKey.code.val.length ≤ 10000)
    (outcome : VerifySplitFixture.Full.SuffixOutcome flags tx i input coin out) :
    Paired flags tx i input coin out := by
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  have text := FullTruncated.installed short small
  obtain ⟨_, _, _, _, _, run, _⟩ := outcome
  obtain ⟨s, array, count, items, back, t, path, call, body, order, ret, result, cleanup⟩ := run
  obtain ⟨_, _, last, failed, pushes, reader, trace, loc, no, opcode, _, req, reply, _⟩ := body
  obtain ⟨main, _, branch, dest, frees, done⟩ := cleanup
  obtain ⟨entry, toCall⟩ := paired text (fills path)
  obtain ⟨here, toRead⟩ := paired entry (reached pushes)
  have read := trace.mono CoreSequence.within
  have readPair := paired_segment_closed VerifySequencePool.ordinary CoreSequence.gap here read
    (by rw [loc]; decide)
  have del := release req.1 req.2.1 reply
  have after := here.after read
  have returned := finish after del ret
  obtain ⟨_, _, tail, _, step, rfl⟩ := ret
  have loaded := (paired after (del.trans (checked (tail.tail step)))).1
  have skip := branch.mono CoreSequence.within
  have skipPair := paired_segment_closed VerifySequencePool.ordinary CoreSequence.gap loaded skip
    (by rw [dest]; decide)
  refine ⟨s, array, count, items, last, failed, _, main, path, toCall ?_, call, toRead ?_,
    reader, readPair, loc, no, opcode, returned, order, result, skipPair, dest,
    finish (loaded.after skip) (CoreSequence.destroy frees) done⟩
  · rw [call.1]
    decide
  rw [reader]
  decide

set_option linter.hashCommand false in
#assert_axioms liftRun

end BtcLean.Impl.ISA.RV64.SailCheck.FullSuffix
