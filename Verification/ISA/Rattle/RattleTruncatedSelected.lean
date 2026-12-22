import RattleTruncatedObserved

/-!
  # Core's reached truncated input and the full x86-64 caller continuation

  The checked evaluator supplies the failed unlocking return. The
  processor starts there at VerifyScript+324. Both models take the
  same failed branch, skip the null stack and return through the
  same guard at +836 without an intervening service.

  Checked claims:
  * The loaded transaction and selected P2PKH input produce a reached
    failed return agreeing with the independent scriptCheck.
  * Twenty-four Rattle cycles restore the caller and observe status 15
    at its actual address for every admitted processor initialization.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase coreAMD64VerifyScript)
open BtcLean.Impl.ISA.EvalImages (coreAMD64EvalScriptBase)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open Core.SplitScript (src)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {sig pk hash tail : List UInt8} {op : UInt8}

/-- The reached interpreter failure supplies the processor entry
with the original script and mapped verifier bytes. -/
def ReachedTruncation (flags : Script.Flags) (m : Memory) (sig : List UInt8)
    (entry failed : State) : Prop :=
  CheckedTrace permissions ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, m, 0x6000⟩
    entry ∧ UnlockingCall coreAMD64VerifyScriptBase sp 0x6000 0xc0ffee (flagRegisters flags)
    m entry ∧ Eval.Truncated.Path permissions coreAMD64EvalScriptBase sp 0x6000
    (flagRegisters flags 9) (coreAMD64VerifyScriptBase + 324) src sig entry failed ∧
    Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) failed.mem

/-- The already reached failed interpreter and its caller frame
supply the processor continuation, with the same status and return. -/
theorem retire_truncated {m : Memory} {empty : Bool} {flags : Script.Flags} {prior : State}
    (h : Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src sig
      ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown,
        flagMemory m empty sig pk, 0x6000⟩ prior)
    (short : sig.length ≤ 3840) (small : pk.length ≤ 10000) :
    let initial := flagMemory m empty sig pk
    ∃ entry failed guard out,
      ReachedTruncation flags initial sig entry failed ∧ TruncatedRetired flags failed guard out ∧
      Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src sig
        ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, initial, 0x6000⟩ out := by
  intro initial
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have incoming := Split.original (sig := sig) small
  have unlock := Split.unlockingInPage small short
  obtain ⟨entry, failed, before, start, result, _, _⟩ := h
  have code := Eval.preserve (before.trans result.trace) ctx.text ctx.exec
  obtain ⟨saved, nulls, retained⟩ :=
    Truncated.frame (r := flagRegisters flags) ctx.status start result
  have value := (retained _ _ unlock.reader.key.2.1 ctx.away).trans ctx.value
  obtain ⟨_, _, _, _, _, _, _, pc, thread, restored, no, _⟩ := id result
  obtain ⟨_, _, top, bp, _⟩ := start.1
  obtain ⟨rsp, _, rbp, _⟩ := restored
  rw [top, BitVec.add_assoc] at rsp
  obtain ⟨guard, out, retired⟩ := truncated_retire code ctx.read ctx.tls value
    (retained.link incoming.2) saved pc thread rsp (rbp.trans bp) no nulls ctx.exec
  have exit := retired.checked.1
  refine ⟨entry, failed, guard, out, ⟨before, start, result, ?_⟩, retired,
    entry, failed, before, start, result, exit, ?_⟩
  · rw [Verify.part_eq] at code
    exact code
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, same⟩ := exit
  rw [same]
  exact retained

/-- For a P2PKH input with a truncated first unlocking push, the
selected call reaches the failed branch. Its 24 processor cycles
through RET give the same false verdict and physical error 15. -/
theorem core_truncated_of_weight (flags : Script.Flags)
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
    ∃ entry failed guard out,
      ReachedTruncation flags initial unlock entry failed ∧
      TruncatedRetired flags failed guard out ∧
      Truncated.Path permissions 0 sp 0x6000 0xc0ffee 0x5000 src unlock
        ⟨coreAMD64VerifyScriptBase, flagRegisters flags, .unknown, initial, 0x6000⟩ out ∧
      out.regs 0 = 0 ∧ (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = 15 ∧
      TruncatedCycles flags failed out := by
  intro unlock initial
  obtain ⟨loaded, verdict, _, reached, _⟩ :=
    truncatedReturn_of_weight flags weight member ordered selected spent sig short bad pk size
  have small : coin.output.scriptPubKey.code.val.length ≤ 10000 := by
    rw [pk, Spend.keyHashLength size]
    decide
  obtain ⟨entry, failed, guard, out, path, run, checked⟩ := retire_truncated reached short small
  obtain ⟨_, _, _, no, reported, _⟩ := checked.readback
  have status := reported (by change (0x4000 : BitVec 64) ≠ 0; decide)
  exact ⟨loaded, verdict, entry, failed, guard, out, path, run, checked, no, status,
    run.observe status⟩

#assert_axioms ReachedTruncation
#assert_axioms retire_truncated
#assert_axioms core_truncated_of_weight

end BtcLean.Impl.ISA.X86.Rattle
