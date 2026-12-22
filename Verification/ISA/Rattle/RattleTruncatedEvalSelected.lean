import RattleTruncatedEvalObserved

/-!
  # The selected unlocking failure through both Core returns

  The initial transaction and the unlocking script reach the failed
  GetOp test. The processor then runs from that state through the
  error handler, interpreter RET and final verifier RET.

  Checked claims:
  * A truncated first token yields false under the selected flags
    in scriptCheck and in the verifier at its restored caller.
  * Fifty-four processor cycles report 15 at the actual error slot.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase)
open BtcLean.Impl.ISA.EvalImages (coreAMD64EvalScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open Core.SplitScript (src)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {sig hash tail : List UInt8} {op : UInt8}

/-- The checked entry and reached reader failure provide the same
starting state and RAM to the measured interpreter continuation.
Both resulting returns belong to one checked verifier path. -/
theorem retire_truncated_eval {m : Memory} {flags : Script.Flags} {data : Word} {prior : State}
    (h : Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 data sig
      ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, m, 0x6000⟩ prior)
    (ctx : Context permissions m 0 sp 0x6000 (flagRegisters flags 9) 0xc0ffee)
    (link : Link permissions m sp (flagRegisters flags 9) 0x5000)
    (safe : DisjointRead (sp - 96) 96 (0x6000 + 40) 8) :
    ∃ entry test failed guard out,
      TruncatedEvalRun flags m data sig entry test failed guard out ∧
      Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 data sig
        ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, m, 0x6000⟩ out := by
  obtain ⟨entry, _, before, start, ⟨test, _, priorPath, failure, _⟩, _, _⟩ := h
  have nz : flagRegisters flags 9 ≠ 0 := by change (0x4000 : BitVec 64) ≠ 0; decide
  have word : (flagRegisters flags 9).toNat % 4 = 0 := by
    change (0x4000 : BitVec 64).toNat % 4 = 0
    decide
  obtain ⟨failed, returns, first, pc, thread, restored, no, write⟩ :=
    truncated_eval_retire failure (by decide) (by decide) nz word
  have result : Eval.Truncated.Path permissions coreAMD64EvalScriptBase sp 0x6000
      (flagRegisters flags 9) (coreAMD64VerifyScriptBase + 324) data sig entry failed := by
    obtain ⟨last, _, trace, dec, step, rfl⟩ := id returns
    refine ⟨test, last, priorPath, failure, trace, dec, step, pc, thread, restored, no, ?_⟩
    rw [Eval.Truncated.writeError, ite_eq_right nz, write]
  have code := Eval.preserve (before.trans result.trace) ctx.text ctx.exec
  obtain ⟨saved, nulls, retained⟩ :=
    Truncated.frame (r := flagRegisters flags) ctx.status start result
  have value := (retained _ _ safe ctx.away).trans ctx.value
  obtain ⟨_, _, top, bp, _⟩ := start.1
  obtain ⟨rsp, _, rbp, _⟩ := restored
  rw [top, BitVec.add_assoc] at rsp
  obtain ⟨guard, out, retired⟩ := truncated_retire code ctx.read ctx.tls value
    (retained.link link) saved pc thread rsp (rbp.trans bp) no nulls ctx.exec
  have exit := retired.checked.1
  refine ⟨entry, test, failed, guard, out,
    ⟨⟨before, start, result, ?_⟩, priorPath, failure, returns, first, write, retired⟩,
    entry, failed, before, start, result, exit, ?_⟩
  · rw [Verify.part_eq] at code
    exact code
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ := exit
  rw [same]
  exact retained

/-- The loaded P2PKH transaction reaches the reader failure at +533.
Both processors continue for 54 cycles and return to the restored
caller with the independent false decision and physical error 15. -/
theorem core_truncated_eval_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (short : input.scriptSig.code.val.length ≤ 3840) (bad : Script.Token.read op tail = none)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let unlock := input.scriptSig.code.val
    let initial := flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
      unlock coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
    ∃ entry test failed guard out,
      TruncatedEvalRun flags initial src unlock entry test failed guard out ∧
      Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src unlock
        ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, initial, 0x6000⟩ out ∧
      out.regs 0 = 0 ∧ (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15 ∧
      TruncatedEvalCycles flags test failed out := by
  intro unlock initial
  obtain ⟨loaded, verdict, _, reached, _⟩ :=
    truncatedReturn_of_weight flags weight member ordered selected spent sig short bad pk size
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  let supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have ctx := Split.context (sig := unlock) small
  have incoming := Split.original (sig := unlock) small
  have read := (Split.unlockingInPage small short).reader
  obtain ⟨entry, test, failed, guard, out, run, checked⟩ :=
    retire_truncated_eval reached ctx incoming.2 read.key.2.1
  obtain ⟨_, _, _, no, reported, _⟩ := checked.readback
  have status := reported (by change (0x4000 : BitVec 64) ≠ 0; decide)
  exact ⟨loaded, verdict, entry, test, failed, guard, out, run, checked, no, status,
    run.observe status⟩

#assert_axioms retire_truncated_eval
#assert_axioms core_truncated_eval_of_weight

end BtcLean.Impl.ISA.X86.Rattle
