import BtcLean.Impl.ISA.Spend.FlaggedConstructors
import BtcLean.Impl.ISA.Spend.UnexpectedWitnessAgreement

/-!
  # Selecting the P2PKH constructor branch on both btcd targets

  For two complete pushes, an unexpected witness is the only
  remaining constructor rejection. On the nil-error branch the
  original Script verdict still depends on the signature and key.
  A disabled witness check permits the stripped transaction even
  if the supplied transaction carries witness data.

  Checked claims:
  * The two constructors return the represented engines when no
    witness violates the independent P2PKH rule.
  * Otherwise both reject before Execute and Script rejects.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- Whenever witness enforcement permits this selected P2PKH spend,
both constructors return the initialized engine. The remaining
Script requirement is the clear-flags verdict plus the DER gate. -/
theorem keyHash_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (combo : flags.witness = true → flags.p2sh = true)
    (allowed : flags.witness = true → tx.inputWitness i = []) :
    scriptCheck flags coins i tx =
      (scriptCheck .none coins i tx && (!flags.derSig || Der.isStrict signature.data.dropLast)) ∧
    ∃ mr mx rv x, Returned mr mx flags tx.body i input input.scriptSig.code.val
      coin.output.scriptPubKey.code.val rv x ∧ Observed mr mx flags tx.body i rv x ∧
      (flags.witness = true →
        readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
        readLE mx 0x4048 8 = word (tx.inputWitness i).length) := by
  have rule := scriptCheck_keyHashFlags flags ordered selected spent seq pk size
  have ok : (!flags.witness || (tx.inputWitness i).isEmpty) = true := by
    cases on : flags.witness with
    | false => rfl
    | true => rw [allowed on]; rfl
  rw [ok, Bool.and_true] at rule
  refine ⟨rule, ?_⟩
  rw [pk]
  have bounds := TxLimits.of_weight weight member
  have small := seq.pairLength.trans (by decide : 1050 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have nz : word (payToPubKeyHashScript hash).length ≠ 0 := by rw [keyHashLength size]; decide
  have r := ConstructorCaller.place bounds selected rfl small short
    RV64.EngineWitness.WithWitness.fits
  have g := ConstructorCaller.place bounds selected rfl small short
    X86.EngineWitness.WithWitness.fits
  obtain ⟨rv, x, paths⟩ := construct r g seq.parses (keyHashParses size) nz
    (isPayToScriptHash_keyHashScript size) (witnessProgram?_keyHashScript hash) combo
  refine ⟨_, _, rv, x, paths, paths.observed, fun on => ?_⟩
  rw [allowed on]
  exact ⟨(r.loader.complete.witnessCaller r.installed).2,
    (g.loader.complete.witnessCaller g.installed).2⟩

/-- For admissible flags the selected witness determines whether both
constructors reject with Script or both return the represented engines.
The latter case makes no claim about the eventual Execute return. -/
theorem classify_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else
      ∃ mr mx rv x, Returned mr mx flags tx.body i input input.scriptSig.code.val
        coin.output.scriptPubKey.code.val rv x ∧ Observed mr mx flags tx.body i rv x := by
  split
  · rename_i unexpected
    have length : coin.output.scriptPubKey.code.val.length = 25 := by
      rw [pk, keyHashLength size]
    apply UnexpectedWitness.agree_of_weight weight member ordered selected spent seq.parses
      (by rw [pk]; exact keyHashParses size) (seq.pairLength.trans (by decide)) (by omega)
      (List.ne_nil_of_length_pos (by omega)) _ _ unexpected.1 (combo unexpected.1) unexpected.2
    · rw [pk]
      exact isPayToScriptHash_keyHashScript size
    rw [pk]
    exact witnessProgram?_keyHashScript hash
  rename_i ordinary
  have empty : flags.witness = true → tx.inputWitness i = [] := by
    intro on
    by_contra ne
    exact ordinary ⟨on, ne⟩
  obtain ⟨_, mr, mx, rv, x, run, seen, _⟩ :=
    keyHash_of_weight weight member ordered selected spent seq pk size combo empty
  exact ⟨mr, mx, rv, x, run, seen⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
