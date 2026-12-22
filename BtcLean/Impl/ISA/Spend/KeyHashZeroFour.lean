import BtcLean.Impl.ISA.Spend.KeyHashCoreEmptyObserved
import BtcLean.Impl.ISA.Spend.KeyHashZeroObserved
import BtcLean.Impl.ISA.RV64.VerifyZeroOutcome
import BtcLean.Impl.ISA.X86.VerifyZeroPublic

/-!
  # Four public P2PKH rejections with a zero-length signature

  A nonempty unexpected witness can stop a btcd constructor. Both Core
  callers first encounter the failure in the locking script. The error
  registers must therefore be read at the return point each path took.

  Checked claims:
  * Both btcd paths and both Core callers reject the same selected spend.
  * The four original links, verdicts and both Core error slots are observable together.
  * Each btcd caller receives error 63, 10 or 21 with the correct description pointer and length.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagRegisters)
open RV64.EngineWitness (window)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {op : UInt8} {key : Token} {flags : Flags}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

/-- With a zero-length signature followed by one key push, the two Core callers see zero
and the same error on the selected input. -/
theorem agree_core_zeroSignature_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ rc xc, CoreEmptySignatureObserved flags tx i input coin hash key
      (scriptCheck flags coins i tx) rc xc := by
  obtain ⟨rc, rpath, rpc, restore, a0, rstatus⟩ :=
    RV64.VerifySplitFixture.Flagged.existsZeroReturn_of_weight flags weight member
      ordered selected spent push pk size
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, replies⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.zeroReturn_of_weight flags weight member
      ordered selected spent push pk size
  obtain ⟨loaded, origin, target, u, xc, reached, xpath, xpc, tls, regs, rax, xstatus⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.existsZeroReturn_of_weight flags weight member
      ordered selected spent push pk size
  exact ⟨rc, xc, scriptCheck_keyHashZeroSignature flags ordered selected spent push pk size,
    rpath, replies, ⟨loaded, origin, target, u, reached, xpath⟩, ⟨rpc, xpc⟩, ⟨restore, tls, regs⟩,
    ⟨a0, rax⟩, rstatus.trans xstatus.symm, rstatus⟩

/-- Both btcd and Core executions on the selected input reach their
original public callers with the same rejected Script verdict. -/
structure FourZeroSignatureObserved (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (op : UInt8) (key : Token) (ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- The witness test selects the btcd constructor or Execute error. -/
  engines : GoZeroSignatureObserved flags tx i input coin hash op key ok rv x
  /-- Both Core checks restore the caller with the same first failure. -/
  core : CoreEmptySignatureObserved flags tx i input coin hash key ok rc xc

/-- For a zero-length signature and one nonempty key push the four public
returns agree with Script, including every permitted btcd scratch choice. -/
theorem agree_zeroSignature_four_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroSignaturePush input.scriptSig.code.val op key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoZeroSignature flags coins i tx input coin hash op key ∧
    ∃ rv x rc xc, FourZeroSignatureObserved flags tx i input coin hash op key
      (scriptCheck flags coins i tx) rv x rc xc := by
  obtain ⟨run, rv, x, go⟩ :=
    agree_go_zeroSignature_of_weight weight member ordered selected spent push pk size combo
  obtain ⟨rc, xc, core⟩ :=
    agree_core_zeroSignature_of_weight weight member ordered selected spent push pk size
  exact ⟨run, rv, x, rc, xc, go, core⟩

/-- The public links, btcd error interfaces, Core result registers
and caller-owned error words agree on the same four executions. -/
theorem FourZeroSignatureObserved.readbacks {ok : Bool}
    (run : FourZeroSignatureObserved flags tx i input coin hash op key ok rv x rc xc) :
    (rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000) ∧
    (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
    else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok) ∧
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok :=
  ⟨⟨run.engines.pc.1, run.engines.pc.2, run.core.pc⟩, run.engines.abi, run.core.abi⟩

/-- Both btcd constructors return error 63 for an unexpected witness.
Otherwise Execute returns error 10 after a matching hash or error 21
after a mismatch, each with its original message pointer and length. -/
theorem FourZeroSignatureObserved.errors {ok : Bool}
    (run : FourZeroSignatureObserved flags tx i input coin hash op key ok rv x rc xc) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      ErrorAt rv.mem (rv.regs 12) 63 0x5aa906 40 ∧ ErrorAt x.mem (x.regs 1) 63 0xad21c8 40
    else if Hash160.hash160 key.data = hash then
      ErrorAt rv.mem (rv.regs 11) 10 0x5ae763 44 ∧ ErrorAt x.mem (x.regs 3) 10 0xad607b 44
    else
      ErrorAt rv.mem (rv.regs 11) 21 (window 6) 21 ∧ ErrorAt x.mem (x.regs 3) 21 (window 6) 21 := by
  have path := run.engines.engines
  unfold GoZeroSignatureAt at path
  dsimp only at path
  by_cases early : flags.witness = true ∧ tx.inputWitness i ≠ []
  · rw [ite_eq_left early] at path ⊢
    obtain ⟨_, _, _, _, _, rvError, xError, _⟩ := path
    exact ⟨rvError, xError⟩
  rw [ite_eq_right early] at path ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, stopped⟩ := path
  have halt := stopped.paths
  by_cases same : Hash160.hash160 key.data = hash
  · rw [ite_eq_left same] at halt ⊢
    obtain ⟨_, _, _, r, z⟩ := halt
    obtain ⟨_, _, _, _, _, _, _, _, _, r⟩ := r
    obtain ⟨_, _, _, _, _, _, _, _, _, z⟩ := z
    obtain ⟨_, _, _, _, r, _⟩ := r
    obtain ⟨_, _, _, _, z, _⟩ := z
    obtain ⟨_, _, _, reply, _⟩ := r
    simp only [RV64.Execute.PushReply, Bool.false_eq_true, ↓reduceIte] at reply
    obtain ⟨_, _, _, rvError⟩ := reply
    obtain ⟨_, _, _, _, _, _, _, _, _, _, xError, _⟩ := z
    exact ⟨rvError, xError⟩
  rw [ite_eq_right same] at halt ⊢
  exact halt.errors

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
