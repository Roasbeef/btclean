import BtcLean.Impl.ISA.Spend.KeyHashDerTerminal

/-!
  # The two btcd Execute returns for a non-strict signature

  An unexpected witness can end construction before CHECKSIG. On the
  ordinary path the key comparison selects the original verifier, and
  the signature fixes a single error for all the runtime responses.

  Checked claims:
  * An enabled failed DER test gives both public Execute rejections.
  * An unexpected witness keeps its earlier constructor return.
  * Both cases report the independent Script verdict for the selected input.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {fault : DerFailure}

/-- For all the original service responses, both real constructors lead
to checked replies and the selected signature error at Execute's caller. -/
def ExecutedDer (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (fault : DerFailure) : Prop :=
  let sig := input.scriptSig.code.val
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Observed mr mx flags tx.body i rv x ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash signature key rv x r g ∧
    ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
      DigestReached mr mx flags tx.body i sig hash signature key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ∀ rl rr xl xr, ∃ rf xf,
        CheckReached mr mx flags tx.body i sig hash signature key rv x z w rl rr xl xr rf xf ∧
        ∃ t v, VerifierReached mr mx flags tx.body i sig signature key rf xf t v ∧
          ∃ p q, ParserReached mr mx flags tx.body i signature key t v p q ∧
            ∃ method a b, EncodingReached mr mx flags tx.body i signature key p q method a b ∧
              ∃ c d, LengthReached mr mx flags tx.body i signature method p q a b c d ∧
                ∀ rb ra rs xb xa xs, ∃ vr vx,
                  DerTerminal mr mx flags i signature method rf xf p q a b c d fault
                    rb ra rs xb xa xs vr vx (scriptCheck flags coins i tx)

/-- Every pair of reached length decisions for a non-strict signature
returns the classified failure at both original public callers. -/
theorem EncodingDecision.rejectDer
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (on : flags.derSig = true) (malformed : Der.isStrict signature.data.dropLast = false)
    (bad : DerFailure.classify signature.data = some fault) :
    ExecutedDer flags coins i tx input coin hash signature key fault := by
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  rw [on, malformed] at rule
  have reject : scriptCheck flags coins i tx = false := by simpa using rule
  refine ⟨mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, test⟩ :=
    checks rl rr xl xr
  rw [ite_eq_left on] at test
  obtain ⟨c, d, length⟩ := test
  refine ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, length, ?_⟩
  rw [reject]
  exact length.rejectDer enc parser calls check run bad

/-- The two Go results come from construction on unexpected witness and
from the classified signature failure in Execute in all other cases. -/
def GoDer (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    UnexpectedWitness.Agreement flags coins i tx input coin
  else ∃ fault, DerFailure.classify signature.data = some fault ∧
    ExecutedDer flags coins i tx input coin hash signature key fault

/-- Given a matching commitment and failed DER test, both btcd targets
reject at the return selected by the original flags and witness. -/
theorem der_execute_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (combo : flags.witness = true → flags.p2sh = true) (on : flags.derSig = true)
    (malformed : Der.isStrict signature.data.dropLast = false) :
    scriptCheck flags coins i tx = false ∧
      GoDer flags coins i tx input coin hash signature key := by
  have branches := encoding_of_weight weight member ordered selected spent seq pk size combo
  unfold GoDer
  split
  · rename_i early
    rw [ite_eq_left early] at branches
    exact ⟨branches.1, branches⟩
  rename_i ordinary
  rw [ite_eq_right ordinary, ite_eq_left same] at branches
  obtain ⟨fault, bad⟩ := classified_of_malformed
    (List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1) malformed
  have result := branches.rejectDer pk on malformed bad
  refine ⟨?_, fault, bad, result⟩
  have rule := branches.1
  rw [on, malformed] at rule
  simpa using rule

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
