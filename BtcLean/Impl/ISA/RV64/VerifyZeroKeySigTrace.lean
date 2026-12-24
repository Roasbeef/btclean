import BtcLean.Impl.ISA.RV64.VerifyZeroKeySigSelected

/-!
  # The loaded RV64 path to EvalChecksig for an empty key

  The instruction traces meet at the same states as the allocator,
  hash methods and comparison. Retain both vector headers and the
  checker fields from that execution.

  Checked claims:
  * For a matching commitment the loaded caller reaches the first
    helper instruction with a checked return address, both original
    operands and a readback of the selected transaction and input.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

open Core.SequencePool (headers payload)
open BtcLean.Script (Flags)
open KeyHash (VectorAfterPair Decided VectorEqualSuccess VectorEntered VectorAtSigCall SigContext)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call y result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {op : UInt8} {flags : Flags}

/-- Each successful comparison extends the same service trace through
the deletion of its temporary result and into the opcode handler. -/
theorem ZeroKeyCheckSigThrough.witness {next : State → State → State → Prop}
    (h : ZeroKeyCheckSigThrough flags sig hash signature s t next) :
    ∃ out w z, ZeroKeyTrace t z ∧ next out w z := by
  unfold ZeroKeyCheckSigThrough at h
  obtain ⟨out, w, u, v, seen, y, z, pass, path, _, post⟩ :=
    ZeroKeyDecisionThroughAt.witness h
  have decision : ZeroKeyReachedDecision flags sig hash signature s t u v := ⟨out, w, seen⟩
  obtain ⟨_, drop, after⟩ := pass.1
  exact ⟨out, w, z, .trans decision.trace (.trans (.operand drop)
    (.block (after.trans path))), post⟩

open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {block : BtcLean.Block}

omit supplied in
/-- The loaded RV64 VerifyScript path reaches the linked EvalChecksig
entry on a matching empty-key commitment with the actual input vectors,
flags, return address and selected transaction. -/
theorem zeroKeySigTrace_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 [] = hash) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ s w z call,
      ZeroKeyExecution flags tx i input coin call ∧
      ZeroKeySigCall (supplied := caller) flags hash signature.data s w z call ∧
      call.pc = coreRV64EvalCheckSigBase ∧ call.regs 1 = coreRV64EvalScriptBase + 7352 ∧
      WitnessView permissions call.mem (s.regs 18) empty ∧
      Core.Legacy.Readback.body call.mem (readLE call.mem (r 14 + 8) 8) = tx.body ∧
      (readLE call.mem (r 14 + 20) 4).toNat = i := by
  intro raw empty sig pk r caller
  let _caller : Core.CallerMemory (BitVec 64) := caller
  obtain ⟨load, s, t, start, every⟩ :=
    zeroKeySigCall_of_weight flags weight member selected seq lock size eq
  obtain ⟨_, w, z, seen, call, invoked, read⟩ := every.witness
  refine ⟨load, s, w, z, call, ?_, invoked, invoked.entry.args.1,
    invoked.entry.args.2.1, read⟩
  unfold ZeroKeyExecution
  rw [lock.trans (Spend.keyHashEncoding size)]
  exact .trans start.trace (.trans seen (.block invoked.entry.trace))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
