import BtcLean.Impl.ISA.X86.EngineWitnessFlagCache
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchAccess

/-!
  # The flagged x86-64 exceptional digest reaches ECDSAVerify

  The checked nil cache selects the direct verifier. The checker
  record and linked selector calls preserve the engine and transaction.

  Checked claims:
  * The measured digest return reaches the actual primitive entry.
  * The callee retains the selected flags, input and live transaction.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside priorSpan)
open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

variable {body : TxBody} {input : TxIn} {l n v g c : State} {scratch : Memory}

private theorem dispatchCode {heap : Memory}
    (caller : ConstructorCaller m body i input sig (Script.payToPubKeyHashScript hash) segments)
    (kept : Core.Heap.Preserved live old 296 m heap) : DispatchImages heap := by
  have fit := caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have code := installed caller.loader.valid fit caller.loader.sigSmall caller.loader.pkSmall
    caller.installed
  refine dispatchImagesIn code.2.1 ?_ (legacyInstalledIn code.1) (checkPlacedIn code.1) kept
  apply code.1.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The selected caller's own nil cache routes the exceptional digest
through the linked check methods to the actual ECDSA primitive. -/
theorem RemovalReached.dispatch
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (caller : ConstructorCaller m body i input sig (Script.payToPubKeyHashScript hash) segments)
    (ok : q.regs 7 = 0)
    (entry : LegacyHashAt m body i hash signature.data method j n v)
    {cutState requestState : State} (cut : SigningCut v cutState 75)
    (request : SingleRequest cutState requestState) (grant : SingleGrant scratch requestState g)
    (returned : SingleReturned g c) (fields : ConstructorView m c.mem flags i) :
    ∃ h e f, DispatchAt j c h ∧ SelectorAt h e ∧ CryptoAt h e f ∧
      ConstructorView m f.mem flags i ∧ TxFixture.BodyAt f.mem (window 0 + 8) i body ∧
      Core.Heap.Preserved live old 296 m f.mem := by
  have nil := reached.noCache route back choice result parser verifier check run
  obtain ⟨h, state⟩ := returned.submitWith grant request cut entry (reached.site route parser ok)
    nil (dispatchCode caller)
  obtain ⟨e, select⟩ := state.route
  obtain ⟨f, crypto⟩ := select.invoke state
  have frame := crypto.frame select
  have before := (returned.kept grant request cut entry).trans state.call.kept
  have kept : Core.Heap.Preserved live old 296 m f.mem :=
    before.trans fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  have seen : ConstructorView m f.mem flags i := by
    apply fields.after
    intro addr width read
    refine (frame _ _ (read.apart ?_ ?_)).trans (state.call.frame _ _ (read.apart ?_ ?_))
    all_goals exact separate (by decide) (by decide) (by decide)
  exact ⟨h, e, f, state, select, crypto, seen, caller.embedded seen (transactionKept kept), kept⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
