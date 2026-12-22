import BtcLean.Impl.ISA.Spend.KeyHashConstructors
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSha
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSha

/-!
  # Both flagged btcd engines request SHA-256 of the selected key

  Start Execute on the engines returned by NewEngine. Each linked
  handler pops its duplicate key and obtains a zeroed output array
  from the modeled allocator. The next checked calls enter Sum256
  before any cryptographic service replies.

  Checked claims:
  * The two hash calls retain the key following OP_0.
  * Both constructor returns and both SHA-256 requests use the same
    flag word, selected input, body and second scriptSig payload.
  * The SHA-256 entries expose all required memory permissions.
  * The independent Script rule still has its DER and verdict gates.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open RV64.EngineWitness (window)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {mr mx : Memory} {flags : Flags} {body : TxBody} {i : Nat} {input : TxIn}
  {sig hash : List UInt8} {signature key : Token} {rv : Btcd.RiscV.State} {x : X86.State}

/-- Both SHA-256 calls read the same second item and retain the original
consensus flags and the transaction embedded by the two constructors. -/
structure ShaReached (mr mx : Memory) (flags : Flags) (body : TxBody) (i : Nat)
    (sig hash : List UInt8) (signature key : Token)
    (rv : Btcd.RiscV.State) (x : X86.State) (r : Btcd.RiscV.State) (g : X86.State) : Prop where
  /-- The original RV64 engine reaches the mapped SHA-256 entry. -/
  rvSha : RV64.EngineWitness.WithWitness.ReachedSha mr sig hash signature key rv r
  /-- The original x86-64 engine reaches the mapped SHA-256 entry. -/
  xSha : X86.EngineWitness.WithWitness.ReachedSha mx sig hash signature key x g
  /-- The argument registers name equal lengths and the same key bytes. -/
  same : (r.regs 11).toNat = (g.regs 3).toNat ∧
    ∀ j, j < (r.regs 11).toNat → r.mem (r.regs 10 + word j) = g.mem (g.regs 0 + word j)
  /-- The RV64 engine retains the supplied flags and selected index. -/
  rvFields : ConstructorView mr r.mem flags i
  /-- The x86-64 engine retains the supplied flags and selected index. -/
  xFields : ConstructorView mx g.mem flags i
  /-- The RV64 engine still addresses the complete stripped transaction. -/
  rvBody : TxFixture.BodyAt r.mem (window 0 + 8) i body
  /-- The x86-64 engine still addresses the same stripped transaction. -/
  xBody : TxFixture.BodyAt g.mem (window 0 + 8) i body

/-- Both btcd constructors reach the checked hash call on
the same original key even with an OP_0 signature. -/
theorem Returned.shaInitial
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : InitialPushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ r g, ShaReached mr mx flags body i sig hash signature key rv x r g := by
  obtain ⟨ri, xi⟩ := run.digestImages
  obtain ⟨_, rd⟩ := run.rvPath.duplicateInitial ri seq size
  obtain ⟨_, xd⟩ := run.xPath.duplicateInitial xi seq size
  obtain ⟨_, rc⟩ := rd.dispatch run.rvPath ri size
  obtain ⟨_, xc⟩ := xd.dispatchInitial run.xPath xi seq size
  obtain ⟨_, _, rh⟩ := rc.digest ri
  obtain ⟨_, _, xh⟩ := xc.digestInitial xi seq
  obtain ⟨r, rs⟩ := rh.shaInitial ri seq
  obtain ⟨g, xs⟩ := xh.shaInitial xi seq
  have rf := run.rvPath.view.after rs.fixed
  have xf := run.xPath.view.after xs.fixed
  refine ⟨r, g, rs, xs, ⟨rs.length.trans xs.length.symm, ?_⟩, rf, xf,
    run.rvCaller.embedded rf (RV64.EngineWitness.KeyHash.transactionKept rs.data.kept),
    run.xCaller.embedded xf (X86.EngineWitness.KeyHash.transactionKept xs.data.kept)⟩
  intro j hj
  rw [rs.length] at hj
  exact (rs.input j hj).trans (xs.input j hj).symm

/-- The successful constructors suffice for both checked Execute prefixes
to reach SHA-256 on the original key, before any crypto response. -/
theorem Returned.sha
    (run : Returned mr mx flags body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    ∃ r g, ShaReached mr mx flags body i sig hash signature key rv x r g := by
  exact Returned.shaInitial run (.inl seq) size

/-- For both selected callers that pass the witness rule, the public
constructors return live engines and Execute reaches SHA-256 on the
actual second push. Script still requires the DER gate and verdict. -/
theorem sha_of_weight {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {coin : Coin}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (combo : flags.witness = true → flags.p2sh = true)
    (allowed : flags.witness = true → tx.inputWitness i = []) :
    scriptCheck flags coins i tx =
      (scriptCheck .none coins i tx && (!flags.derSig || Der.isStrict signature.data.dropLast)) ∧
    ∃ mr mx rv x r g, Returned mr mx flags tx.body i input input.scriptSig.code.val
      coin.output.scriptPubKey.code.val rv x ∧ Observed mr mx flags tx.body i rv x ∧
      (flags.witness = true →
        readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
        readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
      ShaReached mr mx flags tx.body i input.scriptSig.code.val hash signature key rv x r g := by
  obtain ⟨rule, mr, mx, rv, x, run, observed, seen⟩ :=
    keyHash_of_weight weight member ordered selected spent seq pk size combo allowed
  rw [pk] at run ⊢
  obtain ⟨r, g, calls⟩ := run.sha seq size
  exact ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, calls⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
