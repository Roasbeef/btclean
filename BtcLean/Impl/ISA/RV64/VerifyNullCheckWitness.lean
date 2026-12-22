import BtcLean.Impl.ISA.RV64.VerifyNullRejectWitness
import BtcLean.Impl.ISA.RV64.VerifyNullCheckWeight

/-!
  # A concrete RV64 CHECKSIG return after OP_0

  Checked claims:
  * A matching key reaches the empty signature handler on the same comparison path.
  * The original caller reads a zero verdict and error 2.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out result : State} {sig hash : List UInt8} {flags : Flags}
  {array fresh : Word}
variable {key : Script.Token} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
open KeyHash (VectorEntered VectorEqualSuccess)

/-- One set of hash responses and the comparison reply on the same
execution reach the CHECKSIG handler with an empty signature. -/
def NullReachedCheckSig [Core.CallerMemory (BitVec 64)] (flags : Flags) (sig hash : List UInt8)
    (key : Script.Token) (array fresh : Word) (s t out w z : State) : Prop :=
  ∃ u v y, NullReachedDecisionAt flags sig hash key array fresh s t out w u v ∧
    VectorEqualSuccess hash [] key.data 0 (payload 1) array v y (lockingFrame flags s w) ∧
    CheckedTrace permissions y z ∧
    VectorEntered hash [(0, []), (payload 1, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w)

/-- The universal CHECKSIG path supplies a specific execution that
satisfies its continuation with the same intermediate states. -/
theorem NullCheckSigThrough.witness [Core.CallerMemory (BitVec 64)]
    {next : State → State → State → Prop}
    (h : NullCheckSigThrough flags sig hash key array fresh s t next) :
    ∃ out w z, NullReachedCheckSig flags sig hash key array fresh s t out w z ∧
      next out w z := by
  unfold NullCheckSigThrough at h
  obtain ⟨out, w, u, v, seen, y, z, pass, trace, start, post⟩ := h.witness
  exact ⟨out, w, z, ⟨u, v, y, seen, pass, trace, start⟩, post⟩

/-- The installed input reaches CHECKSIG, publishes the false item
and returns to the verifier's caller along one checked path. -/
def NullReturnedSignature (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (key : Script.Token) (result : State) : Prop :=
  let raw := Core.Legacy.image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ array fresh s t digest w v back out,
    NullHashEntry flags sig hash key array fresh s t ∧
    NullReachedCheckSig flags sig hash key array fresh s t digest w v ∧
    v.pc = EvalImages.coreRV64EvalScriptBase + 2240 ∧
    NullReturnState flags key.data s v.mem ∧
    readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
    readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
    SavedNullPair flags v.mem key.data ∧
    WitnessView permissions v.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
    (readLE v.mem (r 14 + 20) 4).toNat = i ∧
    NullResult flags hash key.data array s w v back empty ∧
    NullResultExit flags hash key.data s back out empty ∧
    NullResultReturned flags key.data out result

/-- One invocation of the installed caller runs through the hash,
comparison, CHECKSIG, interpreter return and final RET. The result is false
with error 2 and the caller's registers restored. -/
theorem NullRejectsSignature.witness
    (h : NullRejectsSignature flags tx i input coin hash key false) :
    ∃ result, NullReturnedSignature flags tx i input coin hash key result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 2 := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨load, array, fresh, s, t, entry, path⟩ := h
  obtain ⟨digest, w, v, branch, pc, saved, word, bit, copy, witness, body, index,
    back, out, result, helper, leave, returned, _⟩ := path.witness
  refine ⟨result, ⟨load, array, fresh, s, t, digest, w, v, back, out, entry, branch,
    pc, saved, word, bit, copy, witness, body, index, helper, leave, returned⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, link, restored, no, status, _⟩ := returned
  exact ⟨link, restored, no, status⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
