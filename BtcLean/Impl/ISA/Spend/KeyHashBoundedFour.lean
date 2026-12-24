import BtcLean.Impl.ISA.Spend.KeyHashPushedFour
import BtcLean.Impl.ISA.Spend.KeyHashGoBounded
import BtcLean.Impl.ISA.Spend.KeyHashZeroKeyCore

/-!
  # Four verdicts for two bounded P2PKH data pushes

  The unlocking script consists of two complete data pushes of at most
  520 bytes each. Either push may be empty, in any of its encodings.
  Each binary returns the verdict of the independent Script interpreter.

  Checked claims:
  * The four public returns agree with Script for every such input.
  * All four return addresses and each caller's result fields are read back.
  * Both Core status words hold the same error code.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagRegisters LegacyScratch)
open BtcLean.Secp256k1 (Point)
open Core.SecpParse (Faithful)

set_option autoImplicit false
set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token} {flags : Flags}
  {rv rc : Btcd.RiscV.State} {x xc : X86.State}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {w : LegacyScratch} {size : hash.length = 20}

/-- A nonempty key enters the signature checks. An empty key is refused
by all four binaries. Both cases keep the complete executions. -/
def FourBoundedKeyHashObserved (encode : Point → Vector UInt8 64)
    (compact : Nat → Nat → Vector UInt8 64) (w : LegacyScratch)
    (flags : Flags) (coins : List Coin) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (size : hash.length = 20)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  let sig := input.scriptSig.code.val
  let ok := scriptCheck flags coins i tx
  FourPushedKeyHashObserved encode compact w flags coins tx i input coin hash signature key size
    rv x rc xc ∨
  (key.data = [] ∧ ZeroKeyPush sig signature key.opcode ∧
    GoZeroKey flags coins i tx input coin hash signature key.opcode ∧
    GoZeroKeyObserved flags tx i input coin hash signature key.opcode ok rv x ∧
    CoreZeroKeyObserved flags tx i input coin hash signature ok rc xc)

/-- Two bounded data pushes give four agreeing public returns for any
faithful object representation and allowed scratch values. -/
theorem agree_boundedKeyHash_four_with
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (reads : BoundedKeyHashReads input.scriptSig.code.val signature key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (rep : Faithful encode compact) (w : LegacyScratch) :
    ∃ rv x rc xc, FourBoundedKeyHashObserved encode compact w flags coins tx i input coin
      hash signature key size rv x rc xc := by
  rcases BoundedKeyHashReads.pair_iff.mp reads with pair | ⟨empty, push⟩
  · obtain ⟨rv, x, rc, xc, run⟩ :=
      agree_pushedKeyHash_four_with weight member ordered selected spent pair pk size combo rep w
    exact ⟨rv, x, rc, xc, .inl run⟩
  obtain ⟨run, rv, x, go⟩ :=
    agree_go_zeroKey_of_weight weight member ordered selected spent push pk size combo
  obtain ⟨rc, xc, core⟩ :=
    agree_core_zeroKey_of_weight weight member ordered selected spent push pk size
  exact ⟨rv, x, rc, xc, .inr ⟨empty, push, run, go, core⟩⟩

/-- Every case exposes the four return addresses, the selected btcd
error interfaces and both Core verdicts and status words. -/
theorem FourBoundedKeyHashObserved.readbacks
    (run : FourBoundedKeyHashObserved encode compact w flags coins tx i input coin
      hash signature key size rv x rc xc) :
    let ok := scriptCheck flags coins i tx
    (rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000) ∧
    (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
    else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok) ∧
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  rcases run with pushed | ⟨_, _, _, go, core⟩
  · exact pushed.readbacks
  exact ⟨⟨go.pc.1, go.pc.2, core.pc.1, core.pc.2⟩, go.abi, core.abi⟩

/-- Both Core callers read the same error code. -/
theorem FourBoundedKeyHashObserved.sameStatus
    (run : FourBoundedKeyHashObserved encode compact w flags coins tx i input coin
      hash signature key size rv x rc xc) :
    (readLE rc.mem 0x4000 4).truncate 32 =
      (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 := by
  rcases run with pushed | ⟨_, _, _, _, core⟩
  · exact pushed.status.1
  exact core.status.1.trans core.status.2.symm

/-- If the independent reader consumes exactly two data pushes of 0 to
520 bytes, all four binaries return the Script verdict. -/
theorem agree_boundedKeyHash_four_of_reads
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
    ∃ rv x rc xc, FourBoundedKeyHashObserved Core.SecpParse.pointBytes Core.SecpParse.pairBytes
      (.uniform (fun _ => 0)) flags coins tx i input coin hash signature key size rv x rc xc ∧
      (rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000) ∧
      (if flags.witness = true ∧ tx.inputWitness i ≠ [] then
        (rv.regs 11 == 0) = ok ∧ (x.regs 3 == 0) = ok
      else (rv.regs 10 == 0) = ok ∧ (x.regs 0 == 0) = ok) ∧
      (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
      ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
      ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  obtain ⟨rv, x, rc, xc, run⟩ := agree_boundedKeyHash_four_with weight member ordered selected
    spent ⟨parsed, tokens, push, bound, keyPush, limit⟩ pk size combo
    Core.SecpParse.faithful_example (.uniform (fun _ => 0))
  exact ⟨rv, x, rc, xc, run, run.readbacks⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
