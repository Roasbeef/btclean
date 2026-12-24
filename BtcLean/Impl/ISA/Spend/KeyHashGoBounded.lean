import BtcLean.Impl.ISA.Spend.KeyHashBoundedReads
import BtcLean.Impl.ISA.Spend.KeyHashGoObserved
import BtcLean.Impl.ISA.Spend.KeyHashZeroObserved
import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyErrors

/-!
  # Both btcd verdicts for two bounded P2PKH data pushes

  The read hypotheses cover the entire unlocking script. Either push
  can be empty. The two returned states retain the actual constructor
  or Execute path together with the original service quantifiers.

  Checked claims:
  * The selected spent coin and transaction determine the same public
    verdict on both architectures as the independent Script interpreter.
  * The exact caller addresses and verdict registers are observable
    for each of the three cases.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer TokenizerImages
open RV64.EngineWitness (window)

set_option autoImplicit false
set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The checked path for the two returned states retains the original
pushes, the universal service result and the observed Script verdict. -/
def GoBoundedKeyHashObserved (flags : Flags) (coins : List Coin) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (rv : Btcd.RiscV.State) (x : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let ok := scriptCheck flags coins i tx
  (PushSequence sig [signature, key] ∧
    GoKeyHash flags coins i tx input coin hash signature key ∧
    GoKeyHashObserved flags tx i input coin hash signature key ok rv x) ∨
  (signature.data = [] ∧ ZeroSignaturePush sig signature.opcode key ∧
    GoZeroSignature flags coins i tx input coin hash signature.opcode key ∧
    GoZeroSignatureObserved flags tx i input coin hash signature.opcode key ok rv x) ∨
  (key.data = [] ∧ ZeroKeyPush sig signature key.opcode ∧
    GoZeroKey flags coins i tx input coin hash signature key.opcode ∧
    GoZeroKeyObserved flags tx i input coin hash signature key.opcode ok rv x)

/-- Both linked returns restore their caller's instruction address
and expose the Script verdict through the active error interface. -/
theorem GoBoundedKeyHashObserved.readbacks {rv : Btcd.RiscV.State} {x : X86.State}
    (run : GoBoundedKeyHashObserved flags coins tx i input coin hash signature key rv x) :
    let ok := scriptCheck flags coins i tx
    (rv.pc = 0x5000 ∧ x.pc = 0x5000) ∧
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
    else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok := by
  rcases run with ⟨_, _, pair⟩ | ⟨_, _, _, pair⟩ | ⟨_, _, _, pair⟩ <;>
    exact ⟨pair.pc, pair.abi⟩

/-- Every pair of complete bounded data pushes reaches both btcd
callers with the verdict of the selected Script input. -/
theorem agree_go_boundedKeyHash_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (reads : BoundedKeyHashReads input.scriptSig.code.val signature key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    ∃ rv x, GoBoundedKeyHashObserved flags coins tx i input coin hash signature key rv x := by
  rcases BoundedKeyHashReads.pair_iff.mp reads with pair | ⟨empty, pushes⟩
  · rcases pair with regular | ⟨op, other, same, zero⟩
    · obtain ⟨run, rv, x, paths⟩ :=
        agree_go_keyHash_of_weight weight member ordered selected spent regular pk size combo
      exact ⟨rv, x, .inl ⟨regular, run, paths⟩⟩
    obtain ⟨rfl, tail⟩ := List.cons.inj same
    obtain ⟨rfl, _⟩ := List.cons.inj tail
    obtain ⟨run, rv, x, paths⟩ :=
      agree_go_zeroSignature_of_weight weight member ordered selected spent zero pk size combo
    exact ⟨rv, x, .inr (.inl ⟨rfl, zero, run, paths⟩)⟩
  obtain ⟨run, rv, x, paths⟩ :=
    agree_go_zeroKey_of_weight weight member ordered selected spent pushes pk size combo
  exact ⟨rv, x, .inr (.inr ⟨empty, pushes, run, paths⟩)⟩

/-- Two complete data reads of up to 520 bytes each, including two
empty pushes, suffice to observe the Script verdict at both public
return sites for the selected P2PKH input. -/
theorem agree_go_boundedKeyHash_of_reads
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (parsed : Parses input.scriptSig.code.val)
    (tokens : Token.readAll input.scriptSig.code.val = [signature, key])
    (push : signature.opcode.toNat ≤ 78) (bound : signature.data.length ≤ 520)
    (keyPush : key.opcode.toNat ≤ 78) (limit : key.data.length ≤ 520)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    let ok := scriptCheck flags coins i tx
    ∃ rv x, GoBoundedKeyHashObserved flags coins tx i input coin hash signature key rv x ∧
      (rv.pc = 0x5000 ∧ x.pc = 0x5000) ∧
      if flags.witness = true ∧ tx.inputWitness i ≠ [] then
        (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
      else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok := by
  obtain ⟨rv, x, run⟩ := agree_go_boundedKeyHash_of_weight weight member ordered selected spent
    ⟨parsed, tokens, push, bound, keyPush, limit⟩ pk size combo
  exact ⟨rv, x, run, run.readbacks⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
