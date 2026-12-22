import BtcLean.Impl.ISA.Spend.KeyHashFlaggedFour
import BtcLean.Impl.ISA.Spend.KeyHashZeroFour
import BtcLean.Impl.ISA.Spend.KeyHashPushPair

/-!
  # Agreement for a bounded signature push and a nonempty key push

  We keep the opcode, width and bytes of both pushes. A nonempty
  signature enters the existing signature checks. A zero-length one
  may use any of the four encodings, including a five-byte header.

  Checked claims:
  * The original transaction, selected coin and flags give four equal public decisions.
  * All four return addresses, both btcd error interfaces and both Core statuses are read back.
  * The independent reader and the two payload bounds suffice to select the proof.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagRegisters)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token} {flags : Flags}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}

open BtcLean.Secp256k1 (Point)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)
open Core.SecpParse (Faithful)

variable {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {w : LegacyScratch} {size : hash.length = 20}

/-- Empty and nonempty signatures have distinct execution paths.
Each branch keeps both the universal btcd result and all four returns. -/
def FourPushedKeyHashObserved (encode : Point → Vector UInt8 64)
    (compact : Nat → Nat → Vector UInt8 64) (w : LegacyScratch)
    (flags : Flags) (coins : List Coin) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (size : hash.length = 20)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let ok := scriptCheck flags coins i tx
  (PushSequence sig [signature, key] ∧
    GoKeyHash flags coins i tx input coin hash signature key ∧
    FourKeyHashObserved encode compact w flags tx i input coin hash signature key size
      (scriptCheck .none coins i tx) ok rv x rc xc) ∨
  (signature.data = [] ∧ ZeroSignaturePush sig signature.opcode key ∧
    GoZeroSignature flags coins i tx input coin hash signature.opcode key ∧
    FourZeroSignatureObserved flags tx i input coin hash signature.opcode key ok rv x rc xc)

/-- With any faithful object representation and allowed scratch values,
a bounded signature push followed by one nonempty key push yields
four agreeing public returns. -/
theorem agree_pushedKeyHash_four_with
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : KeyHashPushes input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (rep : Faithful encode compact) (w : LegacyScratch) :
    ∃ rv x rc xc, FourPushedKeyHashObserved encode compact w flags coins tx i input coin
      hash signature key size rv x rc xc := by
  rcases seq with regular | ⟨op, other, same, empty⟩
  · obtain ⟨run, rv, x, rc, xc, paths⟩ :=
      agree_keyHash_four_with weight member ordered selected spent regular pk size combo rep w
    exact ⟨rv, x, rc, xc, .inl ⟨regular, run, paths⟩⟩
  obtain ⟨rfl, tail⟩ := List.cons.inj same
  obtain ⟨rfl, _⟩ := List.cons.inj tail
  obtain ⟨run, rv, x, rc, xc, paths⟩ :=
    agree_zeroSignature_four_of_weight weight member ordered selected spent empty pk size combo
  exact ⟨rv, x, rc, xc, .inr ⟨rfl, empty, run, paths⟩⟩

/-- A signature push of any supported width yields four public
decisions using the concrete object representation and zero scratch. -/
theorem agree_pushedKeyHash_four_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : KeyHashPushes input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    ∃ rv x rc xc, FourPushedKeyHashObserved Core.SecpParse.pointBytes Core.SecpParse.pairBytes
      (.uniform (fun _ => 0)) flags coins tx i input coin hash signature key size rv x rc xc :=
  agree_pushedKeyHash_four_with weight member ordered selected spent seq pk size combo
    Core.SecpParse.faithful_example (.uniform (fun _ => 0))

/-- Both first-token cases expose the four return PCs, both selected
btcd error interfaces and both Core verdicts and error slots together. -/
theorem FourPushedKeyHashObserved.readbacks
    (run : FourPushedKeyHashObserved encode compact w flags coins tx i input coin
      hash signature key size rv x rc xc) :
    let ok := scriptCheck flags coins i tx
    (rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000) ∧
    (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
    else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok) ∧
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  rcases run with ⟨_, _, full⟩ | ⟨_, _, _, empty⟩
  · exact full.readbacks
  exact empty.readbacks

/-- The Core status words agree on the exact first failure or success.
For a zero-length signature the hash match selects false evaluation or the
earlier equality error. -/
theorem FourPushedKeyHashObserved.status
    (run : FourPushedKeyHashObserved encode compact w flags coins tx i input coin
      hash signature key size rv x rc xc) :
    (readLE rc.mem 0x4000 4).truncate 32 =
      (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 ∧
    (readLE rc.mem 0x4000 4).truncate 32 =
      if signature.data = [] then
        (if Hash160.hash160 key.data = hash then 2 else 11 : BitVec 32)
      else
        (RV64.VerifySplitFixture.Flagged.pairStatus flags hash signature.data key.data
          (scriptCheck .none coins i tx) (scriptCheck flags coins i tx)).truncate 32 := by
  rcases run with ⟨seq, _, full⟩ | ⟨zero, _, _, empty⟩
  · rw [ite_eq_right (List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1)]
    exact full.core.status
  rw [ite_eq_left zero]
  exact empty.core.status

/-- If the independent reader consumes exactly two bounded data pushes
and the key has at least one byte, both btcd error interfaces and
both Core registers and status words agree with the Script verdict. -/
theorem agree_pushedKeyHash_four_of_reads
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (parsed : Parses input.scriptSig.code.val)
    (tokens : Token.readAll input.scriptSig.code.val = [signature, key])
    (push : signature.opcode.toNat ≤ 78) (bound : signature.data.length ≤ 520)
    (pos : 0 < key.data.length) (limit : key.data.length ≤ 520)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    let ok := scriptCheck flags coins i tx
    ∃ rv x rc xc, FourPushedKeyHashObserved Core.SecpParse.pointBytes Core.SecpParse.pairBytes
      (.uniform (fun _ => 0)) flags coins tx i input coin hash signature key size rv x rc xc ∧
      (rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000) ∧
      (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
        (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
      else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok) ∧
      (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  have seq := KeyHashPushes.pair_iff.mpr ⟨parsed, tokens, push, bound, pos, limit⟩
  obtain ⟨rv, x, rc, xc, run⟩ :=
    agree_pushedKeyHash_four_of_weight weight member ordered selected spent seq pk size combo
  exact ⟨rv, x, rc, xc, run, run.readbacks⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
