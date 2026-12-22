import RattleReleaseCycles
import RattleVerifySelected

/-!
  # The selected Core array delete and public return

  Retain the request made by the reached P2PKH destructor. The last
  array release always uses the four-slot vector, independently of
  the branch and the payloads released earlier.

  Checked claims:
  * All four public branches reach the measured array request.
  * Eleven cycles through CALL, the existing service and twelve cycles
    through RET give the actual Script answer and status in physical RAM.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (readLE)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase coreAMD64VerifyScript)
open BtcLean.Secp256k1
open Core.SecpParse (Faithful)
open Core.Legacy (image)

set_option maxRecDepth 65536

open BtcLean.Impl.Btcd.RiscV (Word storeLE)
open VerifyWitness (sp)
open Core.SequencePool (headers)

section

variable {flags : Script.Flags} {ok yes : Bool} {ptr address : Word}
  {hash signature key : List UInt8} {origin target u back out : State}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {size : hash.length = 20} {w : LegacyScratch}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The reached destructor issues the actual last array delete in
each of the comparison, encoding, key and checker branches. -/
theorem RetiredPair.request
    (h : RetiredPair encode sig w flags tx i coin hash signature key size
      ptr address origin target u back out ok yes) :
    ∃ pre call, ArrayCall yes (headers 4) pre call back := by
  rw [RetiredPair] at h
  by_cases wrong : Hash160.hash160 key ≠ hash
  · rw [ite_eq_left wrong] at h
    obtain ⟨rfl, _, _, _, _, _, _, _, _, ⟨deleted, _⟩, _⟩ := h
    exact deleted.request
  rw [ite_eq_right wrong] at h
  by_cases bad : flags.derSig = true ∧ Der.isStrict signature.dropLast = false
  · rw [ite_eq_left bad] at h
    obtain ⟨rfl, _, _, _, _, _, _, ⟨deleted, _⟩, _⟩ := h
    exact deleted.request
  rw [ite_eq_right bad] at h
  rcases h with ⟨_, _, rfl, _, _, _, _, ⟨deleted, _⟩, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨deleted, _⟩, _⟩
  · exact deleted.request
  exact deleted.request

end

variable {hash : List UInt8}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

/-- The two nonempty pushes select the actual sized-delete request.
Eleven processor cycles push the response link and reach the service.
Its checked reply feeds twelve more cycles on the same RAM, restoring
the caller with the public Script verdict and exact status. -/
theorem core_release_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (rep : Faithful encode sig) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    let ok := Script.scriptCheck .none coins i tx
    let yes := Script.scriptCheck flags coins i tx
    let code := pairStatus flags hash left.data right.data ok yes
    LoadedPair flags tx i input coin ∧ ∃ ptr address origin target u pre call back out,
      ReachedComparison flags
        (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
          input.scriptSig.code.val coin.output.scriptPubKey.code.val)
        input.scriptSig.code.val hash left.data right.data ptr address origin target u ∧
      RetiredPair encode sig w flags tx i coin hash left.data right.data size
        ptr address origin target u back out ok yes ∧
      PairOutcome encode sig w flags tx i coin hash left.data right.data size
        ptr address origin target u out ok yes ∧
      ArrayCall yes (headers 4) pre call back ∧
      pre.pc = coreAMD64VerifyScriptBase + 798 ∧
      Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) pre.mem ∧
      call.mem = storeLE 8 pre.mem (sp + 1864#64) (coreAMD64VerifyScriptBase + 836) ∧
      respond call = some back ∧ back.mem = call.mem ∧
      back.pc = coreAMD64VerifyScriptBase + 836 ∧
      Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) back.mem ∧
      RetireRun flags yes back out ∧
      out.regs 0 = Verify.answer yes ∧
      (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32 ∧
      VerifyCycles flags yes code back out ∧
      ReleaseCycles flags yes (headers 4) code pre call back out := by
  intro supplied ok yes code
  obtain ⟨loaded, ptr, address, origin, target, u, back, out, reached, retired,
      checked, next, after, run, value, status, cycles⟩ :=
    core_verify_of_weight flags valid weight member ordered selected spent seq pk size rep w
  obtain ⟨pre, call, issued⟩ := retired.request
  have mapped := issued.mapped
  rw [Verify.part_eq] at mapped
  have zero := retired.success
    (Spend.scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk size)
  exact ⟨loaded, ptr, address, origin, target, u, pre, call, back, out, reached, retired, checked,
    issued, issued.pc, mapped, issued.memory, issued.reply, by rw [issued.resumed]; rfl,
    next, after, run, value, status, cycles, issued.execute run status zero⟩

#assert_axioms RetiredPair.request
#assert_axioms core_release_of_weight

end BtcLean.Impl.ISA.X86.Rattle
