import BtcLean.Impl.ISA.X86.EngineWitnessFlagSingle
import BtcLean.Impl.ISA.X86.EngineWitnessStripNext
import BtcLean.Impl.ISA.X86.EngineWitnessStripResult
import BtcLean.Impl.ISA.X86.EngineWitnessCloneRequest
import BtcLean.Impl.ISA.X86.EngineWitnessCloneTypes

/-!
  # The x86-64 script filter under the selected flags

  The ordinary path sees the transaction used by the signature call.
  The original signing text is installed alongside both witness helpers.

  Checked claims:
  * The selected script traverses every checked filter iteration.
  * The same transaction reaches the clone call with both type records.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside interval)
open X86.NewEngine X86.Execute
open KeyHash
open BtcLean.Script

set_option maxRecDepth 65536

variable {i : Nat} {signature : Script.Token} {method : UInt8} {flags : Script.Flags}
  {m : Memory} {a b j s t u v : State} {sig hash : List UInt8} {input : TxIn} {tx : Tx}

/-- The caller with both witness helpers supplies all signing images
and the selected transaction after any permitted writes. -/
theorem signingLayout (caller : ConstructorCaller m tx.body i input sig
    (payToPubKeyHashScript hash) segments) :
    SigningLayout m tx.body i input sig hash := by
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have code := installed caller.loader.valid fit caller.loader.sigSmall caller.loader.pkSmall
    caller.installed
  refine ⟨code.1, code.2.1, ?_⟩
  intro out _ _ held
  exact TxFixture.bodyAt caller.loader.bounds caller.loader.selected caller.loader.script
    caller.loader.sigSmall caller.loader.pkSmall caller.loader.images
    (fun x hx => (held x hx).trans (caller.loader.kept x hx))

/-- The linked script scan returns exactly the selected script without
code separators. The same signing frame then enters the clone helper. -/
structure Filtered (tx : Tx) (i : Nat) (hash : List UInt8) (signature : Token)
    (method : UInt8) (u v t a b : State) : Prop where
  /-- The actual call reaches offset zero and the walk ends at the measured return. -/
  scan : let code := keyHashCode hash signature.data
    ∃ k y z, StripCall u v k ∧ X86.CheckedTrace permissions k y ∧ y.fsBase = k.fsBase ∧
      y.mem = stripMemory k ∧ StripNext y z ∧ StripWalk (u.regs 0) code 0 z t ∧
      readLE t.mem (signingSP + 240) 8 = removalSP + 160 ∧
      readLE t.mem (signingSP + 248) 8 = btcdAMD64BaseSigVerifierVerifyBase + 101 ∧
      ShaReply.argument t.mem (t.regs 0) (t.regs 3) = Sighash.removeCodeSeparators code
  /-- The next link belongs to the same signing caller. -/
  exit : StripReturned (u.regs 0) (keyHashCode hash signature.data) v t
  /-- The selected transaction reaches the clone entry. -/
  entry : CloneAt tx.body i method (u.regs 0) (keyHashCode hash signature.data) t a
  /-- The first allocation request uses that entry. -/
  request : CloneRequest tx.body a b
  /-- The transaction record sizes come from the installed type descriptors. -/
  types : CloneTypes a.mem

/-- The regular mode branch walks the entire script, then requests
space for the selected transaction with the retained type records. -/
theorem filtered (caller : ConstructorCaller m tx.body i input sig
    (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 107) (code : SigningImages v.mem) (size : hash.length = 20) :
    ∃ t a b, Filtered tx i hash signature method u v t a b := by
  have layout := signingLayout caller
  obtain ⟨k, y, z, call, path, fs, mem, next⟩ := cut.firstToken site code size
  have ready := next.firstOfLayout site cut call mem layout size
  obtain ⟨t, walk, exit, read⟩ := call.returned path fs mem next ready (keyHashCode_tokens size)
  obtain ⟨a, entry⟩ := exit.enterCloneOfLayout cut site caller.loader.selected
    caller.loader.script layout
  obtain ⟨b, ask⟩ := entry.request
  have info := (CloneTypes.installed (signingInstalledIn layout.verifier)).after
    (site.kept.trans (entry.call.kept exit cut))
  obtain ⟨bp, link⟩ := exit.saved cut site
  exact ⟨t, a, b, ⟨k, y, z, call, path, fs, mem, next, walk, bp, link, read⟩,
    exit, entry, ask, info⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
