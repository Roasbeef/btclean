import BtcLean.Impl.ISA.X86.EngineWitnessLegacyHashEntry
import BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovedX86

/-!
  # The x86-64 btcd legacy hash entry for a selected input

  Checked claims:
  * The signature's last byte, stripped body, index, full script
    result and actual original caller reach calcSignatureHash.
  * Both allocation scratch choices remain independent.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1 BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Every prior response chain reaches the actual digest request and
the specified continuation on that method and state. -/
def XHashThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool)
    (next : UInt8 → X86.State → Prop) : Prop :=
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
                tx.body i hash signature.data method j t u ∧ next method u

/-- The original verifier's retained call site and the selected method
are available when continuing any checked removal run. -/
theorem XLegacyThrough.withSite {verdict : Bool} {P Q : X86.State → Prop}
    (path : XLegacyThrough tx i input hash signature key verdict P)
    (more : ∀ {r x j method}, RemovalEntry r x j → signature.data.getLast? = some method →
      LegacySite (verifierMemory tx.body i input input.scriptSig.code.val hash) i method j →
      P j → Q j) : XLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, result, rest⟩
  have site := invoke.site step route copy built back choice done entry.encoding.parser ok view
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, invoke, reads, deletion, view, code, digest, result, more invoke view.last site rest⟩

/-- The reached legacy hash method has no response assumed. -/
def XLegacyHash (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  XHashThrough tx i input hash signature key verdict fun _ _ => True

/-- The original inputs reach the linked legacy signing hash routine
with the actual script code and the selected stripped transaction. -/
theorem xLegacyHash (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyHash tx i input hash signature key (scriptCheck .none coins i tx) := by
  apply XLegacyThrough.withSite (xLegacyRemoved bounds ordered selected spent unlock locking
    size same passed)
  rintro _ _ _ method invoke last site ⟨l, k, start, request, saved, code, earlier⟩
  refine ⟨l, k, start, request, saved, code, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, t, removal⟩ := later privateStack
  obtain ⟨u, call⟩ := removal.enterHash invoke site bounds selected rfl unlock size
  exact ⟨b, s, answer, run, mem, view, t, removal, method, u, last, call, trivial⟩

/-- The selected transaction's weight bound supplies the layout limits
for the same checked call and transaction readback. -/
theorem xLegacyHash_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyHash tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyHash (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
