import BtcLean.Impl.ISA.RV64.EngineWitnessFindAt
import BtcLean.Impl.ISA.Spend.KeyHashLegacyFindRV64

/-!
  # The linked deletion scan on the selected RV64 spend

  Checked claims:
  * The original selected input reaches the deletion routine's
    byte-slice allocator with the original checked images.
  * Every pair of permitted allocator scratches yields an empty
    separate output, two intact operands and the initial cursor.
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

/-- The caller's actual installed images survive to the removal
call alongside every earlier state and the independent verdict. -/
theorem RVLegacyThrough.loaded {verdict : Bool} {P Q : State → Prop}
    (path : RVLegacyThrough tx i input hash signature key verdict P)
    (bounds : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : hash.length = 20)
    (more : ∀ {m t x j}, RemovalCall m hash signature t x j →
      StackSetup permissions live old j.mem → EqualCode j.mem → P j → Q j) :
    RVLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result, rest⟩
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have placed := (verifierInstalled valid fit unlock size input).1
  have prior := ((entry.encoding.parser.kept.trans (built.kept back choice done)).trans
    copy.kept).trans (route.kept.trans (step.kept.trans reached.kept))
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result,
    more reached ((DigestLayout.setupIn placed).2.after prior)
      ((equalCodeIn placed).after prior) rest⟩

/-- Each allocation may change its own private stack bytes. Both
responses lead to the original scanner with this same pattern. -/
def RVScanThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) (next : State → Prop) : Prop :=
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
        FindAt hash signature.data 0 0 [] false s ∧ next s

/-- Each reached scan can be continued from its initial cursor
while retaining both earlier allocator choices and input ranges. -/
theorem RVScanThrough.advance {verdict : Bool} {P Q : State → Prop}
    (path : RVScanThrough tx i input hash signature key verdict P)
    (more : ∀ {s}, FindAt hash signature.data 0 0 [] false s → P s → Q s) :
    RVScanThrough tx i input hash signature key verdict Q := by
  apply RVLegacyThrough.advance path
  rintro _ _ _ _ _ ⟨k, l, start, ask, go⟩
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, again⟩ :=
    go scratch
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, atStart, rest⟩ := again privateStack
  exact ⟨b, s, answer, run, mem, atStart, more atStart rest⟩

/-- The selected input reaches the actual scan with an empty
output and both complete argument ranges. -/
theorem rvLegacyScan (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVScanThrough tx i input hash signature key (scriptCheck .none coins i tx) (fun _ => True) := by
  apply RVLegacyThrough.loaded (rvLegacyFind bounds ordered selected spent unlock locking
    size same passed) bounds selected unlock size
  rintro _ _ _ _ call support equal ⟨k, l, start, ask, go⟩
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, v, w, y, z, f, grant, fill, move, copy, result, find, code⟩ := go scratch
  have held := result.kept
  rw [← find.mem] at held
  obtain ⟨g, request⟩ := find.reserve (support.after held) (equal.after held) fill.limit
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, request, ?_⟩
  intro privateStack
  obtain ⟨b, allocation⟩ := request.allocate privateStack
  obtain ⟨s, run, mem, atStart⟩ := allocation.start request
    (allocation.view request find result call equal size)
  exact ⟨b, s, allocation, run, mem, atStart, trivial⟩

/-- A selected transaction within the block weight bound reaches
the same first scan cursor under the explicit runtime services. -/
theorem rvLegacyScan_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVScanThrough tx i input hash signature key (scriptCheck .none coins i tx) (fun _ => True) :=
  rvLegacyScan (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
