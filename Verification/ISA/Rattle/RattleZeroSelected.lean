import RattleZeroRetired

/-!
  # The selected empty-signature input through the x86-64 caller return

  The installed transaction and the comparison continuation come from
  the linked verifier. Rattle executes the last eleven instructions
  through the 96-byte array delete request. The same external service
  reply feeds the twelve instructions through RET on the same RAM.

  Checked claims:
  * Every permitted hash and comparison response yields the checked and processor returns.
  * A reached comparison has a concrete array request, reply and guarded processor return.
  * RAX is zero and physical memory holds 2 on a match or 11 on a mismatch.
  * These claims cover OP_0 as well as all three explicit zero lengths.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages (coreAMD64VerifyScriptBase coreAMD64VerifyScript)
open Verify Verify.SequencePool Verify.SequencePool.KeyHash
open Verify.SequencePool.KeyHash.Backup
open VerifyWitness (sp)
open Core.Legacy (image)
open Core.SequencePool (headers)

set_option maxRecDepth 65536

/-- The linked destructor, service and guarded return have the same
request, response, caller registers and status as the Rattle execution. -/
def ZeroRelease [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash key : List UInt8) (origin target u pre call back out : State) : Prop :=
  let code : Word := if Hash160.hash160 key = hash then 2 else 11
  RetiredZero flags hash key origin target u pre call back out ∧
    NullOutcome flags hash key origin target u out ∧
    ArrayCall false (headers 4) pre call back ∧
    pre.pc = coreAMD64VerifyScriptBase + 798 ∧
    Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) pre.mem ∧
    call.mem = storeLE 8 pre.mem (sp + 1864#64) (coreAMD64VerifyScriptBase + 836) ∧
    respond call = some back ∧ back.mem = call.mem ∧
    back.pc = coreAMD64VerifyScriptBase + 836 ∧
    Mapped coreAMD64VerifyScriptBase (region coreAMD64VerifyScript 0 873) back.mem ∧
    RetireRun flags false back out ∧
    out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored (flagRegisters flags) out.regs ∧
    out.regs 0 = 0 ∧ (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32 ∧
    VerifyCycles flags false code back out ∧
    ReleaseCycles flags false (headers 4) code pre call back out

/-- The processor requests the same delete and resumes on the same
response. Its guarded return observes false and the branch's error word. -/
theorem RetiredZero.cycles [Core.CallerMemory (BitVec 64)] {flags : Script.Flags}
    {hash key : List UInt8} {origin target u pre call back out : State}
    (h : RetiredZero flags hash key origin target u pre call back out) :
    ZeroRelease flags hash key origin target u pre call back out := by
  obtain ⟨checked, issued, run⟩ := h.checked
  obtain ⟨pc, tls, regs, value, status⟩ := checked.readback
  have before := issued.mapped
  have after := run.1.env.code.1
  rw [Verify.part_eq] at before after
  let code : Word := if Hash160.hash160 key = hash then 2 else 11
  have word : (readLE out.mem (flagRegisters flags 9) 4).truncate 32 = code.truncate 32 := by
    rw [status]
    unfold code
    split <;> rfl
  have nz : (code.truncate 32 == 0) = false := by unfold code; split <;> decide
  exact ⟨h, checked, issued, issued.pc, before, issued.memory, issued.reply,
    by rw [issued.resumed]; rfl, run.1.pc, after, run, pc, tls, regs, value, word,
    run.observe word nz, issued.execute run word nz⟩

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {op : UInt8} {key : Script.Token}

/-- Every permitted hash and comparison response on an installed input
with a zero-length signature and a key leads to the same false scriptCheck
result through the final array call and Rattle return. -/
theorem core_zero_replies_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
      NullThroughCompare flags (flagMemory raw empty sig pk) sig hash key.data
        fun origin target u => ∃ pre call back out,
          ZeroRelease flags hash key.data origin target u pre call back out := by
  intro raw empty caller sig lock
  obtain ⟨loaded, verdict, path⟩ :=
    zeroReturn_of_weight flags weight member ordered selected spent seq pk size
  refine ⟨loaded, verdict, path.extend ?_⟩
  intro origin call result target invoked out u _ _ _ reached
  obtain ⟨_, outcome⟩ := reached
  obtain ⟨pre, issued, back, final, retired⟩ := retire_zero outcome size
  exact ⟨pre, issued, back, final, retired.cycles⟩

/-- An empty first push of any permitted width and one nonempty key
reach the original caller through the actual delete and processor return. -/
theorem core_zero_release_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
    ∃ origin target u pre call back out,
      ReachedNullComparison flags (flagMemory raw empty sig pk) sig hash key.data origin target u ∧
      ZeroRelease flags hash key.data origin target u pre call back out := by
  intro raw empty caller sig lock
  obtain ⟨loaded, verdict, path⟩ :=
    core_zero_replies_of_weight flags weight member ordered selected spent seq pk size
  obtain ⟨origin, target, u, reached, pre, call, back, out, released⟩ := path.reached
  exact ⟨loaded, verdict, origin, target, u, pre, call, back, out, reached, released⟩

/-- The one-byte OP_0 encoding followed by a key has the same reached
delete and guarded processor return as the general zero-length case. -/
theorem core_empty_release_of_weight (flags : Script.Flags)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧ Script.scriptCheck flags coins i tx = false ∧
    ∃ origin target u pre call back out,
      ReachedNullComparison flags (flagMemory raw empty sig pk) sig hash key.data origin target u ∧
      ZeroRelease flags hash key.data origin target u pre call back out :=
  core_zero_release_of_weight flags weight member ordered selected spent
    (Spend.ZeroSignaturePush.zero_iff.mpr seq) pk size

#assert_axioms ZeroRelease
#assert_axioms RetiredZero.cycles
#assert_axioms core_zero_replies_of_weight
#assert_axioms core_zero_release_of_weight
#assert_axioms core_empty_release_of_weight

end BtcLean.Impl.ISA.X86.Rattle
