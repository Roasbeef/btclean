import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSingle
import BtcLean.Impl.ISA.RV64.EngineWitnessStripEnter
import BtcLean.Impl.ISA.RV64.EngineWitnessStripResult
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReserve
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneInfo

/-!
  # The RV64 script filter under the selected flags

  The ordinary path sees the transaction used by the signature call.
  The original signing text is installed alongside both witness helpers.

  Checked claims:
  * The selected script traverses every checked filter iteration.
  * The same transaction reaches the clone call with both type records.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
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
    ∃ k y, StripCall v k code ∧ RV64.CheckedTrace permissions k y ∧ StripFrame k.mem y.mem ∧
      StripWalk (u.regs 10) code 0 y t ∧
      ShaReply.argument t.mem (t.regs 10) (t.regs 11) = Sighash.removeCodeSeparators code
  /-- The next link belongs to the same signing caller. -/
  exit : StripReturned (u.regs 10) (keyHashCode hash signature.data) v t
  /-- The selected transaction reaches the clone entry. -/
  entry : CloneAt tx.body i method (u.regs 10) (keyHashCode hash signature.data) t a
  /-- The first allocation request uses that entry. -/
  request : CloneReserve tx.body.inputs.val.length a b
  /-- The transaction record sizes come from the installed type descriptors. -/
  types : CloneInfo a.mem

/-- The regular mode branch walks the entire script, then requests
space for the selected transaction with the retained type records. -/
theorem filtered (caller : ConstructorCaller m tx.body i input sig
    (payToPubKeyHashScript hash) segments)
    (site : LegacyHashAt m tx.body i hash signature.data method j s u)
    (cut : SigningCut u v 116) (size : hash.length = 20) :
    ∃ t a b, Filtered tx i hash signature method u v t a b := by
  have layout := signingLayout caller
  obtain ⟨k, call⟩ := cut.filterOfLayout site layout size
  obtain ⟨y, path, frame, ready⟩ := call.firstToken
  obtain ⟨t, walk, exit, read⟩ := call.returned path frame ready (keyHashCode_tokens size)
  rw [call.args.1, cut.script.1] at walk exit
  obtain ⟨a, entry⟩ := exit.enterCloneOfLayout cut site caller.loader.selected
    caller.loader.script layout
  obtain ⟨b, ask⟩ := entry.reserve
  have info := cloneInfoOfPlaced (signingPlacedIn layout.verifier)
    (site.kept.trans (entry.call.kept exit cut))
  exact ⟨t, a, b, ⟨k, y, call, path, frame, walk, read⟩, exit, entry, ask, info⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
