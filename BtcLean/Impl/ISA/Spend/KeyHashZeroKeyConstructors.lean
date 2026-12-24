import BtcLean.Impl.ISA.Spend.KeyHashZeroKey
import BtcLean.Impl.ISA.Spend.KeyHashConstructors

/-!
  # Both btcd constructors for a bounded data push and an empty key

  A nonempty script can push an empty key with any of the four zero-byte
  encodings. The selected input and the original flags determine whether
  witness enforcement rejects before the interpreter starts.

  Checked claims:
  * Script rejects for every first push, flag word and witness.
  * If witness enforcement permits execution, both engines carry the
    selected transaction and the original scripts into Execute.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {op : UInt8} {signature : Token}
  {flags : Flags}

/-- The selected transaction either rejects during construction with
error 63, or both measured engines return ready to execute the two
scripts. The independent Script verdict is false in both cases. -/
theorem zeroKey_construct_of_weight (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : ZeroKeyPush input.scriptSig.code.val signature op)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    scriptCheck flags coins i tx = false ∧
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else
      ∃ mr mx rv x, Returned mr mx flags tx.body i input input.scriptSig.code.val
        coin.output.scriptPubKey.code.val rv x ∧ Observed mr mx flags tx.body i rv x ∧
        (flags.witness = true →
          readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
          readLE mx 0x4048 8 = word (tx.inputWitness i).length) := by
  refine ⟨scriptCheck_keyHashZeroKey flags ordered selected spent push pk size, ?_⟩
  have small := push.length.trans (by decide : 530 ≤ 10000)
  have short := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  split
  · rename_i unexpected
    have length : coin.output.scriptPubKey.code.val.length = 25 := by
      rw [pk, keyHashLength size]
    apply UnexpectedWitness.agree_of_weight weight member ordered selected spent push.parses
      (by rw [pk]; exact keyHashParses size) small (by omega)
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
  rw [pk]
  have bounds := TxLimits.of_weight weight member
  have nz : word (payToPubKeyHashScript hash).length ≠ 0 := by rw [keyHashLength size]; decide
  have r := ConstructorCaller.place bounds selected rfl small short
    RV64.EngineWitness.WithWitness.fits
  have g := ConstructorCaller.place bounds selected rfl small short
    X86.EngineWitness.WithWitness.fits
  obtain ⟨rv, x, paths⟩ := construct r g push.parses (keyHashParses size) nz
    (isPayToScriptHash_keyHashScript size) (witnessProgram?_keyHashScript hash) combo
  refine ⟨_, _, rv, x, paths, paths.observed, fun on => ?_⟩
  rw [empty on]
  exact ⟨(r.loader.complete.witnessCaller r.installed).2,
    (g.loader.complete.witnessCaller g.installed).2⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
