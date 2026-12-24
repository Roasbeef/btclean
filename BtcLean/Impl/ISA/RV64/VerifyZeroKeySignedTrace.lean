import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceSigned

/-!
  # The RV64 VerifyScript return for a signature beside an empty key

  The key hash matches, so EQUALVERIFY passes and CHECKSIG runs with a
  nonempty signature and a null key. DERSIG can stop it at the encoding
  test. Any other signature reaches the checker, which refuses the key.

  Checked claims:
  * Every admitted hash and comparison reply leads from the selected
    CHECKSIG call to a return of zero. The error is 23 if the encoding
    test fails and 2 otherwise.
  * One trace runs from the loaded VerifyScript entry to that return, with
    one allocator, the four hash methods and the comparison.
  * The returned register and the status word both agree with Script on the
    original transaction, input and spent coin.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open Verify (WitnessView)
open Core.SequencePool (headers)
open BtcLean.Script (Flags)
open Core.Legacy (image)
open KeyHash (AtEncoding)
open KeyHash.Bip66 (allowed)

set_option maxRecDepth 65536

variable {flags : Flags} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {hash xs : List UInt8} {signature : Script.Token} {op : UInt8} {block : BtcLean.Block}
  {s w z call result : State}

/-- The error VerifyScript reports when the only key is empty. A signature
the encoding test refuses is a DER error. Any other one evaluates to false. -/
def emptyKeyStatus (flags : Flags) (xs : List UInt8) : BitVec 32 :=
  if allowed flags xs then 2 else 23

/-- The status is SIG_DER exactly if Script's own encoding test fails. -/
theorem emptyKeyStatus_eq (flags : Flags) (xs : List UInt8) :
    emptyKeyStatus flags xs = 23 ↔
      Script.Interpreter.checkSignatureEncoding flags xs = .error .sigDer := by
  rw [KeyHash.Bip66.rule_result, emptyKeyStatus]
  cases allowed flags xs <;> simp

/-- From the CHECKSIG call, the helper builds and removes the signature
push and tests its encoding. The answer selects one of the two exits. -/
def ZeroKeySignedExit [Core.CallerMemory (BitVec 64)] (flags : Flags) (hash xs : List UInt8)
    (s w z call result : State) (empty : Bool) : Prop :=
  ∃ site next out,
    AtEncoding hash xs [] (firstPtr xs) 0 (headers 4) z call site (lockingFrame flags s w) ∧
    if allowed flags xs then
      ∃ final, ZeroKeyShape flags hash xs s call site next empty final ∧
        ZeroKeyResultExit flags hash xs s final out empty ∧
        ZeroKeyResultReturned flags xs out result
    else
      KeyHash.Bip66.Rejected flags hash xs [] (firstPtr xs) 0 (headers 4) call.regs site next ∧
        ZeroKeyDerExit flags hash xs s next out ∧ ZeroKeyDerReturned flags xs out result

/-- The CHECKSIG call on the selected input returns through the helper,
the interpreter and VerifyScript. The call state still holds the original
witness, transaction body and input index. -/
def ZeroKeySignedReturned [Core.CallerMemory (BitVec 64)] (flags : Flags) (hash xs : List UInt8)
    (tx : Tx) (i : Nat) (s w z result : State) : Prop :=
  let empty := (tx.inputWitness i).isEmpty
  ∃ call, ZeroKeySigCall flags hash xs s w z call ∧
    WitnessView permissions call.mem (s.regs 18) empty ∧
    Core.Legacy.Readback.body call.mem (readLE call.mem (registers flags 14 + 8) 8) = tx.body ∧
    (readLE call.mem (registers flags 14 + 20) 4).toNat = i ∧
    ZeroKeySignedExit flags hash xs s w z call result empty

/-- The selected input reaches CHECKSIG for every allowed service response,
and each of those calls returns to the original caller with this verdict. -/
def ZeroKeyRejectsSigned (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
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
      ∃ result, ZeroKeySignedReturned flags hash signature.data tx i s w z result ∧
        (result.regs 10 == 1) = verdict)

/-- Either exit restores the original caller, returns zero and leaves the
status for the encoding test's answer. -/
theorem ZeroKeySignedExit.outcome [Core.CallerMemory (BitVec 64)] {empty : Bool}
    (h : ZeroKeySignedExit flags hash xs s w z call result empty) :
    result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧ result.regs 10 = 0 ∧
      (readLE result.mem 0x4000 4).truncate 32 = emptyKeyStatus flags xs := by
  obtain ⟨_, _, _, _, path⟩ := h
  unfold emptyKeyStatus
  split at path <;> rename_i choice
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pc, restored, bit, code, _⟩ := path
    exact ⟨pc, restored, bit, by rw [ite_eq_left choice]; exact code⟩
  obtain ⟨_, _, _, _, _, _, _, pc, restored, bit, code, _⟩ := path
  exact ⟨pc, restored, bit, by rw [ite_eq_right choice]; exact code⟩

/-- The helper, the checker or its failed encoding test, and all returns
share their boundary states. -/
theorem ZeroKeySignedExit.trace [Core.CallerMemory (BitVec 64)] {empty : Bool}
    (h : ZeroKeySignedExit flags hash xs s w z call result empty) : ZeroKeyTrace call result := by
  obtain ⟨_, _, _, reached, path⟩ := h
  refine .trans (.encoding reached) ?_
  split at path
  · obtain ⟨_, shape, exit, returned⟩ := path
    exact .trans shape.steps (.trans exit.trace returned.trace)
  obtain ⟨bad, exit, returned⟩ := path
  exact .trans (.rejected bad) (.trans exit.trace returned.trace)

/-- A CHECKSIG call with a nonempty signature and a null key returns zero
from VerifyScript, for either P2SH setting and any selected witness. -/
theorem ZeroKeySigCall.returnSigned [Core.CallerMemory (BitVec 64)] {empty : Bool}
    (h : ZeroKeySigCall flags hash xs s w z call) (signed : xs ≠ [])
    (space : KeyHash.BeforeBuffer (firstPtr xs) 0 (headers 4) xs [])
    (size : hash.length = 20) (bound : xs.length ≤ 520)
    (view : WitnessView permissions call.mem 0x4900 empty) :
    ∃ result, ZeroKeySignedExit flags hash xs s w z call result empty := by
  obtain ⟨site, next, reached, answer⟩ :=
    h.encoding (List.length_pos_of_ne_nil signed) bound space size
  unfold EncodingResult at answer
  split at answer <;> rename_i choice
  · obtain ⟨final, shape⟩ := h.shape reached answer size bound view
    have state := shape.state
    rw [firstPtr, signaturePtr, ite_eq_right signed] at state
    obtain ⟨_, _, selected⟩ := state.selectZeroKey size signed
    obtain ⟨_, depth⟩ :=
      ZeroKeyResultDepth.of_selected shape.state shape.caller shape.view size bound selected
    obtain ⟨out, exit⟩ := depth.exit bound size
    obtain ⟨result, returned⟩ := exit.finishFalse size bound
    exact ⟨result, site, next, out, reached,
      by rw [ite_eq_left choice]; exact ⟨final, shape, exit, returned⟩⟩
  obtain ⟨_, reads, _⟩ := reached.preserved bound
  obtain ⟨out, exit⟩ := h.derExit size bound reads answer
  obtain ⟨result, returned⟩ := exit.finish signed size
  exact ⟨result, site, next, out, reached,
    by rw [ite_eq_right choice]; exact ⟨answer, exit, returned⟩⟩

/-- If HASH160 of the empty key matches and the signature is nonempty,
every admitted service reply returns the Script verdict, false, to the
original RV64 caller. -/
theorem zeroKeyRejectSigned_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (signed : signature.data ≠ [])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash) :
    Script.scriptCheck flags coins i tx = false ∧
      ZeroKeyRejectsSigned flags tx i input coin hash signature
        (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have reject := Spend.scriptCheck_keyHashZeroKey flags ordered selected spent push pk size
  obtain ⟨loaded, s, t, entry, path⟩ :=
    zeroKeySigCall_of_weight flags weight member selected push pk size same
  refine ⟨reject, loaded, s, t, entry, path.extend ?_⟩
  rintro out w z done _ _ ⟨call, invoked, view, body, index⟩
  have bound : signature.data.length ≤ 520 := by
    obtain ⟨_, _, _, _, short, _⟩ := push
    exact short
  have ptr : s.regs 18 = 0x4900 := entry.lock.witness
  obtain ⟨result, exit⟩ := invoked.returnSigned signed
    ((entry.history size done).beforeBuffer bound (by decide)) size bound (ptr ▸ view)
  refine ⟨result, ⟨call, invoked, view, body, index, exit⟩, ?_⟩
  rw [exit.outcome.2.2.1, reject]
  decide

/-- From the CHECKSIG dispatch the helper call and its exit are one trace. -/
theorem ZeroKeySignedReturned.trace [Core.CallerMemory (BitVec 64)]
    (h : ZeroKeySignedReturned flags hash xs tx i s w z result) : ZeroKeyTrace z result := by
  obtain ⟨_, invoked, _, _, _, exit⟩ := h
  exact .trans (.block invoked.entry.trace) exit.trace

/-- On a selected spend with a nonempty signature and an empty key whose
HASH160 is the commitment, the loaded RV64 caller returns false. The error
is SIG_DER if DERSIG refuses the signature and an evaluation failure
otherwise. Both observations agree with Script. -/
theorem zeroKeySignedTrace_of_weight (flags : Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : Spend.ZeroKeyPush input.scriptSig.code.val signature op)
    (signed : signature.data ≠ [])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 [] = hash) :
    let ok := Script.scriptCheck flags coins i tx
    ok = false ∧ ZeroKeyRejectsSigned flags tx i input coin hash signature ok ∧
    ∃ result, ZeroKeyExecution flags tx i input coin result ∧
      result.pc = 0x6200 ∧ GetOp.Restored (registers flags) result.regs ∧
      result.regs 10 = 0 ∧
      (readLE result.mem 0x4000 4).truncate 32 = emptyKeyStatus flags signature.data ∧
      (result.regs 10 == 1) = ok ∧ ((readLE result.mem 0x4000 4).truncate 32 == 0) = ok := by
  obtain ⟨no, returns⟩ :=
    zeroKeyRejectSigned_of_weight flags weight member ordered selected spent push signed pk
      size same
  refine ⟨no, returns, ?_⟩
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, _, entry, path⟩ := returns
  obtain ⟨_, _, _, seen, result, returned, _⟩ := path.witness
  have tail := returned.trace
  obtain ⟨_, _, _, _, _, exit⟩ := returned
  obtain ⟨pc, restored, bit, code⟩ := exit.outcome
  refine ⟨result, ?_, pc, restored, bit, code, ?_⟩
  · unfold ZeroKeyExecution
    rw [pk.trans (Spend.keyHashEncoding size)]
    exact .trans entry.trace (.trans seen tail)
  rw [bit, code, no, emptyKeyStatus]
  split <;> decide

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
