import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyHashEntry
import BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovedRV64

/-!
  # The selected RV64 legacy hash request

  Checked claims:
  * The complete removal trace reaches the linked signing call with
    the parsed method, selected transaction and actual script code.
  * Neither allocator's choice of private scratch affects this result.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

/-- Each pair of independent allocation choices reaches the
signing entry and the indicated continuation on that same state. -/
def RVHashThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) (next : UInt8 → State → Prop) : Prop :=
  RVLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l ∧
    ∀ scratch, ∃ u v w y z f g,
      PatternAllocation scratch signature.data l u ∧ PatternFilled j signature.data u v ∧
      PatternMove j signature.data v w ∧ PatternCopy signature.data w y ∧
      PatternOutput j signature.data y z ∧ PatternFind hash signature.data z f ∧
      findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
        (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode hash signature.data ∧
      FindRequest f g ∧
      ∀ privateStack, ∃ b s, FindAllocation privateStack g b ∧
        RV64.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
        FindAt hash signature.data 0 0 [] false s ∧
        ∃ t, RemovalResult hash signature.data j s t ∧
          ∃ method a, signature.data.getLast? = some method ∧
            LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
              tx.body i hash signature.data method j t a ∧ next method a

/-- The same reached removal entry and parsed method supply the
saved fields of the base signing call. -/
theorem RVLegacyThrough.withSite {verdict : Bool} {P Q : State → Prop}
    (path : RVLegacyThrough tx i input hash signature key verdict P)
    (more : ∀ {method j}, signature.data.getLast? = some method →
      LegacySite (verifierMemory tx.body i input input.scriptSig.code.val hash) i method j →
      P j → Q j) :
    RVLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result, rest⟩
  have site := reached.site step route copy built back choice done entry.encoding.parser ok
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result, more arg.last site rest⟩

/-- This result stops at the actual digest entry point. -/
def RVLegacyHash (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  RVHashThrough tx i input hash signature key verdict fun _ _ => True

/-- After both removal returns, the linked signing method receives
the original transaction, selected index, method and measured script. -/
theorem rvLegacyHash (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyHash tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply RVLegacyThrough.withSite (rvLegacyRemoved bounds ordered selected spent unlock locking
    size same passed)
  rintro method _ last site ⟨k, l, start, ask, go⟩
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, again⟩ :=
    go scratch
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, atStart, t, result⟩ := again privateStack
  obtain ⟨a, call⟩ := result.enterHash site bounds selected rfl unlock size
  exact ⟨b, s, answer, run, mem, atStart, t, result, method, a, last, call, trivial⟩

/-- The selected transaction's weight bound supplies the layout
limits for this same signing entry and argument readback. -/
theorem rvLegacyHash_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyHash tx i input hash signature key (scriptCheck .none coins i tx) :=
  rvLegacyHash (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
