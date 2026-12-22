import BtcLean.Impl.ISA.Spend.KeyHashDerObserved
import BtcLean.Impl.ISA.Spend.KeyHashFlagDerCore

/-!
  # Four public returns on a malformed matching P2PKH spend

  Each binary receives the same transaction, spent coins, selected input,
  flags and pair of pushed items. A nonempty unexpected witness ends the
  Go executions earlier. Core reaches the same SIG_DER return in either
  case. Only the Boolean verdict is compared across implementations.

  Checked claims:
  * A matching commitment and a non-strict signature body under DERSIG
    give a false Script verdict and four checked public rejections.
  * Both pairs retain all their service quantifiers.
  * Each return has a witness with the original public PC.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {fault : DerFailure}

/-- Both Go error interfaces and both Core returns report the supplied
verdict on one selected input, with the original public callers restored. -/
structure DerObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (ok : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- Both Go returns belong to the same constructor or typed failure branch. -/
  engines : GoDerAt flags tx i input coin hash signature key rv x ok
  /-- Both Core checks return SIG_DER from the selected locking script. -/
  core : CoreDerObserved flags tx i input coin hash signature key ok rc xc
  /-- Each return PC names its original public caller. -/
  pc : rv.pc = 0x5000 ∧ x.pc = 0x5000 ∧ rc.pc = 0x6200 ∧ xc.pc = 0x5000

/-- For every weight-bounded selected matching two-push P2PKH spend with
DERSIG and a non-strict signature body, all four binaries reject in
agreement with Script, including the unexpected witness case. -/
theorem agree_der_four_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (combo : flags.witness = true → flags.p2sh = true) (on : flags.derSig = true)
    (malformed : Der.isStrict signature.data.dropLast = false) :
    scriptCheck flags coins i tx = false ∧
    GoDer flags coins i tx input coin hash signature key ∧
    CoreDer flags tx i input coin hash signature key (scriptCheck flags coins i tx) ∧
    ∃ rv x rc xc, DerObserved flags tx i input coin hash signature key
      (scriptCheck flags coins i tx) rv x rc xc := by
  obtain ⟨no, go⟩ := der_execute_of_weight weight member ordered selected spent seq pk size
    same combo on malformed
  obtain ⟨rv, x, engines, pr, px⟩ := go.witness
  obtain ⟨_, core, rc, xc, paths⟩ := agree_der_core_of_weight flags weight member ordered
    selected spent seq pk size same on malformed
  exact ⟨no, go, core, rv, x, rc, xc, engines, paths, pr, px, paths.pc⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
