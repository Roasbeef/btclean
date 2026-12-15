import BtcLean.Impl.ISA.X86.EngineWitnessFindAt
import BtcLean.Impl.ISA.Spend.KeyHashLegacyFindX86

/-!
  # The first x86-64 legacy signature deletion iteration

  Checked claims:
  * Both allocator responses permit independent private stacks.
    The checked prologue and caller establish the actual initial
    cursor, script, pattern and independent output buffer.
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

/-- The two allocations permit independent stack writes, and each run
continues at the first deletion test with both real operands. -/
def XScanThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) (next : X86.State → Prop) : Prop :=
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
          FindAt hash signature.data 0 0 [] false s ∧ next s

/-- The checked initial iteration can be continued without choosing
either allocator's private stack on behalf of the caller. -/
theorem XScanThrough.advance {verdict : Bool} {P Q : X86.State → Prop}
    (path : XScanThrough tx i input hash signature key verdict P)
    (more : ∀ {s}, FindAt hash signature.data 0 0 [] false s → P s → Q s) :
    XScanThrough tx i input hash signature key verdict Q := by
  apply XLegacyThrough.advance path
  rintro _ _ _ _ _ _ ⟨l, k, start, request, saved, code, earlier⟩
  refine ⟨l, k, start, request, saved, code, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, later⟩ := earlier scratch
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result,
    find, inputs, ask, ?_⟩
  intro privateStack
  obtain ⟨b, s, answer, run, mem, view, rest⟩ := later privateStack
  exact ⟨b, s, answer, run, mem, view, more view rest⟩

/-- Every pair of modeled allocation replies reaches the actual
first cursor with the original commitment and full signature push. -/
theorem xLegacyScan (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XScanThrough tx i input hash signature key (scriptCheck .none coins i tx) (fun _ => True) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ :=
    xLegacyFind bounds ordered selected spent unlock locking size same passed
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call,
    arg, step, now, invoke, reads, deletion, view, code, digest, verdict, l, k, start, request,
    saved, images, granted⟩
  have installed := verifierInstalled (body := tx.body)
    (List.getElem?_eq_some_iff.mp selected).choose (bounds.inputs.trans (by decide))
    unlock size input
  have kept := entry.encoding.parser.kept.trans ((((built.kept back choice done).trans
    copy.kept).trans route.kept).trans (invoke.kept step))
  have equal := (equalCodeIn installed.1).after kept
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, invoke, reads, deletion, view, code, digest, verdict, l, k, start, request,
    saved, images, ?_⟩
  intro scratch
  obtain ⟨g, o, dest, z1, z2, z3, grant, header, move, payload, result, find, operands⟩ :=
    granted scratch
  have limit := reads.full.2.2.2.2
  obtain ⟨a, ask⟩ := find.reserve limit
  refine ⟨g, o, dest, z1, z2, z3, a, grant, header, move, payload, result, find, operands,
    ask, ?_⟩
  intro privateStack
  obtain ⟨b, answer⟩ := ask.grant find privateStack
  have view := ask.view answer find result equal size limit
  obtain ⟨s, run, mem, start⟩ := ask.start answer view
  exact ⟨b, s, answer, run, mem, start, trivial⟩

/-- The same cursor is reached for each selected input in a block
satisfying the weight limit. -/
theorem xLegacyScan_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XScanThrough tx i input hash signature key (scriptCheck .none coins i tx) (fun _ => True) :=
  xLegacyScan (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
