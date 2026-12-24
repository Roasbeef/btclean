import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceNull

/-!
  # The RV64 VerifyScript return for two empty P2PKH operands

  The key hash matches, so EQUALVERIFY passes and CHECKSIG runs with two
  null vectors. It succeeds as an opcode and leaves false. VerifyScript
  reads that item and reports an evaluation failure.

  Checked claims:
  * Every admitted hash and comparison reply leads from the selected
    CHECKSIG call to a return of zero with error 2.
  * One trace runs from the loaded VerifyScript entry to that return, with
    one allocator, the four hash methods and the comparison.
  * The register and the status word both agree with Script on the original
    transaction, input and spent coin.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open Verify (WitnessView)
open BtcLean.Script (Flags)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {flags : Flags} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {hash : List UInt8} {signature : Script.Token} {op : UInt8} {block : BtcLean.Block}
  {s w z call result : State}

/-- The CHECKSIG call on the selected input returns through the helper,
the interpreter and VerifyScript. The call state still holds the original
witness, transaction body and input index. -/
def ZeroKeyBothNullReturned [Core.CallerMemory (BitVec 64)] (flags : Flags) (hash : List UInt8)
    (tx : Tx) (i : Nat) (s w z result : State) : Prop :=
  let empty := (tx.inputWitness i).isEmpty
  ∃ call u v out,
    ZeroKeySigCall flags hash [] s w z call ∧
    WitnessView permissions call.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body call.mem (readLE call.mem (registers flags 14 + 8) 8) = tx.body ∧
    (readLE call.mem (registers flags 14 + 20) 4).toNat = i ∧
    KeyHash.NullSigResult call u v ∧ KeyHash.EmptyKeySigPath call u ∧
    ZeroKeyResultExit flags hash [] s v out empty ∧
    ZeroKeyResultReturned flags [] out result

/-- The selected input reaches CHECKSIG for every allowed service response,
and each of those calls returns to the original caller with this verdict. -/
def ZeroKeyRejectsBothNull (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature : Script.Token) (verdict : Bool) : Prop :=
  let raw := image tx.body i coin
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install raw (tx.inputWitness i).isEmpty⟩
  Core.Legacy.Loader.Reads (initial raw (tx.inputWitness i).isEmpty sig pk) tx i input coin
    (r 10) (r 11) (r 14) ∧
  ∃ s t,
    ZeroKeyHashEntry flags sig hash signature s t ∧
    ZeroKeyCheckSigThrough flags sig hash signature s t (fun _ w z =>
      ∃ result, ZeroKeyBothNullReturned flags hash tx i s w z result ∧
        (result.regs 10 == 1) = verdict)

/-- A CHECKSIG call with two null operands returns zero from VerifyScript
with error 2, for either P2SH setting and any selected witness. -/
theorem ZeroKeySigCall.returnBothNull [Core.CallerMemory (BitVec 64)] {empty : Bool}
    (h : ZeroKeySigCall flags hash [] s w z call) (size : hash.length = 20)
    (view : WitnessView permissions call.mem 0x4900 empty) :
    ∃ u v out result, KeyHash.NullSigResult call u v ∧ KeyHash.EmptyKeySigPath call u ∧
      ZeroKeyResultExit flags hash [] s v out empty ∧
      ZeroKeyResultReturned flags [] out result := by
  obtain ⟨u, v, back, direct, resumed, caller, seen⟩ := h.bothResult size view
  obtain ⟨_, _, selected⟩ := resumed.selectBothNull size
  obtain ⟨_, depth⟩ :=
    ZeroKeyResultDepth.of_selected resumed caller seen size (by decide) selected
  obtain ⟨out, exit⟩ := depth.exit (by decide) size
  obtain ⟨result, returned⟩ := exit.finishFalse size (by decide)
  exact ⟨u, v, out, result, back, direct, exit, returned⟩

/-- If HASH160 of the empty key matches and the signature is empty too,
every admitted service reply returns the Script verdict, false, to the
original RV64 caller. -/
theorem zeroKeyRejectBothNull_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (null : signature.data = [])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash) :
    Script.scriptCheck flags coins i tx = false ∧
      ZeroKeyRejectsBothNull flags tx i input coin hash signature
        (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have reject := Spend.scriptCheck_keyHashZeroKey flags ordered selected spent push pk size
  obtain ⟨loaded, s, t, entry, path⟩ :=
    zeroKeySigCall_of_weight flags weight member selected push pk size same
  refine ⟨reject, loaded, s, t, entry, path.extend ?_⟩
  rintro out w z _ _ _ ⟨call, invoked, view, body, index⟩
  rw [null] at invoked
  have ptr : s.regs 18 = 0x4900 := entry.lock.witness
  obtain ⟨u, v, out, result, back, direct, exit, returned⟩ :=
    invoked.returnBothNull size (ptr ▸ view)
  refine ⟨result, ⟨call, u, v, out, invoked, view, body, index, back, direct, exit,
    returned⟩, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, no, _⟩ := returned
  rw [no, reject]
  decide

/-- From the CHECKSIG dispatch the helper call and all three returns share
their boundary states. -/
theorem ZeroKeyBothNullReturned.trace [Core.CallerMemory (BitVec 64)]
    (h : ZeroKeyBothNullReturned flags hash tx i s w z result) : ZeroKeyTrace z result := by
  obtain ⟨_, _, _, _, invoked, _, _, _, back, direct, exit, returned⟩ := h
  exact .trans (.block invoked.entry.trace) (.trans (.emptyKeySig direct)
    (.trans (.ret back.helper.path) (.trans exit.trace returned.trace)))

/-- On a selected spend with two empty pushes whose commitment is HASH160
of the empty key, the loaded RV64 caller returns false with error 2. Its
observed register and error slot both agree with Script. -/
theorem zeroKeyBothNullTrace_of_weight (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (null : signature.data = [])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ZeroKeyRejectsBothNull flags tx i input coin hash signature ok ∧
    ∃ result, ZeroKeyExecution flags tx i input coin result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 2 ∧
      (result.regs 10 == 1) = ok ∧ ((readLE result.mem 0x4000 4).truncate 32 == 0) = ok := by
  obtain ⟨no, returns⟩ :=
    zeroKeyRejectBothNull_of_weight flags weight member ordered selected spent push null pk
      size same
  refine ⟨no, returns, ?_⟩
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, entry, path⟩ := returns
  obtain ⟨_, _, _, seen, result, returned, _⟩ := path.witness
  have tail := returned.trace
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pc, restored, bit, code, _⟩ :=
    returned
  refine ⟨result, ?_, pc, restored, bit, code, ?_⟩
  · unfold ZeroKeyExecution
    rw [pk.trans (Spend.keyHashEncoding size)]
    exact .trans entry.trace (.trans seen tail)
  rw [bit, code, no]
  decide

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
