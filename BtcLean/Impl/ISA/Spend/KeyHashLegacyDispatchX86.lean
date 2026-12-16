import BtcLean.Impl.ISA.X86.EngineWitnessDispatchSite
import BtcLean.Impl.ISA.Spend.KeyHashLegacySingleX86

/-!
  # The checked nil-cache signature dispatch

  Checked claims:
  * Each missing-output SINGLE digest reaches the checker
    on the selected transaction with the actual cache word.
  * The new continuation retains all three allocation choices.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old window)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Continue from the real missing-output hash return and its
checked signature call with all prior choices retained. -/
def XDispatchThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (expected : UInt8) (verdict : Bool)
    (next : X86.State → X86.State → X86.State → Prop) : Prop :=
  XLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ l k, PatternEntry j l ∧ PatternAllocation signature l k ∧
      PatternSaved signature j k ∧ PatternCode k.mem ∧
      ∀ scratch, ∃ g o dest z1 z2 z3 a, BufferGrant patternAllocSP patternPtr
        (X86.Execute.patternLink signature.data.length) scratch k g ∧
        PatternHeader signature g o ∧ PatternMove signature j o dest ∧
        PatternCopy signature.data dest z1 ∧ PatternOutput j signature.data z1 z2 ∧
        PatternFind j hash signature.data z2 z3 ∧
        findAndDelete (ShaReply.argument z3.mem (z3.regs 0) (z3.regs 3))
          (ShaReply.argument z3.mem (z3.regs 7) (z3.regs 6)) = keyHashCode hash signature.data ∧
        FindRequest z3 a ∧ ∀ privateStack, ∃ b s,
          BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) privateStack a b ∧
          X86.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
          FindAt hash signature.data 0 0 [] false s ∧ ∃ t, RemovalResult hash signature.data j s t ∧
            ∃ method u, signature.data.getLast? = some method ∧
              LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
                tx.body i hash signature.data method j t u ∧
              method = expected ∧ ∃ v q, SigningCut u v 75 ∧ SingleRequest v q ∧
                ∀ third, ∃ r y, SingleGrant third q r ∧ SingleReturned r y ∧
                  ShaReply.argument y.mem (y.regs 0) (y.regs 3) =
                    (Sighash.legacy (keyHashCode hash signature.data) tx i
                      expected.toUInt32).bytes ∧
                  ∃ d, DispatchAt j y d ∧ next j y d

/-- The selected engine's empty signature cache remains live
after removal, alongside the saved caller fields. -/
theorem XLegacyThrough.withCache {verdict : Bool} {P Q : X86.State → Prop}
    (path : XLegacyThrough tx i input hash signature key verdict P)
    (more : ∀ {r x j method}, RemovalEntry r x j → signature.data.getLast? = some method →
      LegacySite (verifierMemory tx.body i input input.scriptSig.code.val hash) i method j →
      readLE j.mem (window 0 + 88) 8 = 0 → P j → Q j) :
    XLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result, rest⟩
  have site := invoke.site step route copy built back choice done entry.encoding.parser ok view
  have nil := invoke.noCache step route copy built back choice done entry.encoding.parser
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, invoke, reads, deletion, view, code, digest, result,
    more invoke view.last site nil rest⟩

/-- The actual checked entry to the cache-aware checker. -/
def XLegacyDispatch (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  XDispatchThrough tx i input hash signature key method verdict fun _ _ _ => True

variable {method : UInt8}

/-- Every prior successful allocation leads to the checker call with
the returned exceptional digest, a nil cache and the real saved link. -/
theorem xLegacyDispatch (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    XLegacyDispatch tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := xLegacySingle bounds ordered selected spent unlock locking size same passed
    last single missing
  apply XLegacyThrough.withCache path
  rintro _ _ _ byte _ selectedByte site nil ⟨l, k, start, request, saved, code, earlier⟩
  refine ⟨l, k, start, request, saved, code, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, t, removal, actual, u, raw, call, matching,
    v, q, cut, req, reply⟩ :=
    later privateStack
  have sameMethod := Option.some.inj (selectedByte.symm.trans raw)
  subst byte
  refine ⟨b, s, answer, run, mem, view, t, removal, actual, u, raw, call, matching,
    v, q, cut, req, ?_⟩
  intro third
  obtain ⟨r, y, result, returned, digest⟩ := reply third
  obtain ⟨d, dispatch⟩ := returned.submit result req cut call site nil
    (List.getElem?_eq_some_iff.mp selected).choose (bounds.inputs.trans (by decide)) unlock size
  exact ⟨r, y, result, returned, digest, d, dispatch, trivial⟩

/-- Block weight supplies the concrete layout bounds for the same
digest and its checked dispatch to the signature checker. -/
theorem xLegacyDispatch_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    XLegacyDispatch tx i input hash signature key method (scriptCheck .none coins i tx) :=
  xLegacyDispatch (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
