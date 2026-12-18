import BtcLean.Impl.ISA.Spend.KeyHashLaxRejections
import BtcLean.Impl.ISA.Spend.KeyHashLaxParsed
import BtcLean.Impl.ISA.Spend.KeyHashTwoPushPaths

/-!
  # Clear-flags P2PKH agreement for arbitrary pushed bytes

  The final byte of the first push selects the signing method.
  Neither the key nor either scalar is assumed to parse or to
  be canonical. The paths use the existing runtime and crypto
  contracts at each caller.

  Checked claims:
  * Both btcd calls and both Core calls agree with Script on two data pushes.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Secp256k1
open Core.SecpParse (LaxFields Faithful)
open X86.Verify.SequencePool.KeyHash (LegacyScratch)

variable {i : Nat} {hash left right : List UInt8} {signature key : Token}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}
  {p q : Nat} {method : UInt8} {block : BtcLean.Block} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

set_option maxRecDepth 65536

/-- On matching, well-shaped keys the two parsers select either
a parser rejection or two measured fields. Each case retains all
four caller states and the actual method byte. -/
def LaxKeyPaths (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (choices : LegacyScratch) (verdict : Bool)
    (rv : Btcd.RiscV.State) (x : X86.State) (rc : Btcd.RiscV.State) (xc : X86.State) : Prop :=
  if keyParses key.data = false ∨ Der.parseLax signature.data.dropLast = none then
    verdict = false ∧
      LaxFailedPaths encode tx i input coin hash signature key method choices rv x rc xc
  else
    keyParses key.data = true ∧ ∃ a b p q, LaxFields signature.data.dropLast a b p q ∧
      LaxParsedPaths encode sig tx i input coin hash signature key method a b p q choices
        verdict rv x rc xc

/-- For two nonempty data pushes of any admitted lengths and any
twenty-byte commitment, the four public return states agree with
the clear-flags Script verdict, including all parser failures. -/
theorem agree_p2pkh_four_of_weight (rep : Faithful encode sig)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let ok := scriptCheck .none coins i tx
    ∃ method, signature.data.getLast? = some method ∧
      ∀ choices : LegacyScratch, ∃ rv x rc xc, TwoPushPaths tx i input hash signature key
        (LaxKeyPaths encode sig tx i input coin hash signature key method choices)
        ok rv x rc xc ∧ FourObserved hash key ok rv x rc xc := by
  have ne : signature.data ≠ [] := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  have last := List.getLast?_eq_some_getLast ne
  refine ⟨_, last, ?_⟩
  intro choices
  apply twoPushPaths_of_weight _ weight member ordered selected spent seq pk size
  intro same shape
  by_cases failed : keyParses key.data = false ∨ Der.parseLax signature.data.dropLast = none
  · obtain ⟨reject, rv, x, rc, xc, path, ret⟩ :=
      reject_lax_four_of_weight encode weight member ordered selected spent seq pk size
        same shape last failed choices
    rw [reject]
    refine ⟨rv, x, rc, xc, ?_, ret⟩
    rw [LaxKeyPaths, ite_eq_left failed]
    exact ⟨rfl, path⟩
  · have good : keyParses key.data = true :=
      Bool.eq_true_of_not_eq_false (fun bad => failed (.inl bad))
    cases parsed : Der.parseLax signature.data.dropLast with
    | none => exact (failed (.inr parsed)).elim
    | some rs =>
      obtain ⟨r, s⟩ := rs
      obtain ⟨a, b, p, q, pair⟩ := Core.SecpParse.laxFields_of_parse parsed
      obtain ⟨rv, x, rc, xc, path, ret⟩ :=
        agree_lax_parsed_four_of_weight rep weight member ordered selected spent seq pk size
          same shape good last pair choices
      refine ⟨rv, x, rc, xc, ?_, ret⟩
      rw [LaxKeyPaths, ite_eq_right failed]
      exact ⟨good, a, b, p, q, pair, path⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
