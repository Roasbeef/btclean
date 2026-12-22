import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningExecute
import BtcLean.Impl.ISA.X86.EngineWitnessFlagStrip
import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireSignerReturn

/-!
  # The x86-64 signature verdict from a measured digest

  The signer restores the original verifier frame. The dispatcher
  reads the selected key, shortened signature and digest. CHECKSIG
  publishes that decision under the original consensus flag word.

  Checked claims:
  * The signature request contains the computed legacy digest.
  * Every service reply returns the specified verdict through Execute.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside high)
open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

variable {tx : Tx} {input : TxIn} {l n v g c : State} {scratch : Memory}

/-- Every resumption after the measured dispatch returns the
signature decision computed on the selected legacy digest. -/
def DigestAnswer (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8)
    (verdict : Bool) (a r j c : State) : Prop :=
  let digest := (Script.Sighash.legacy (keyHashCode hash signature.data)
    tx i method.toUInt32).bytes
  ∃ h e f, DispatchAt j c h ∧ SelectorAt h e ∧ CryptoAt h e f ∧
    CryptoAccess f ∧
    ShaReply.argument f.mem (f.regs 0) (f.regs 3) = key.data ∧
    ShaReply.argument f.mem (f.regs 7) (f.regs 6) = signature.data.dropLast ∧
    ShaReply.argument f.mem (f.regs 9) (f.regs 10) = digest ∧ CryptoRequest f ∧
    ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3) (f.regs 7) (f.regs 6)
      (f.regs 9) (f.regs 10) = verdict ∧
    ConstructorView m f.mem flags i ∧ TxFixture.BodyAt f.mem (window 0 + 8) i tx.body ∧
    Core.Heap.Preserved live old 296 m f.mem ∧
    ∀ stack, ∃ resumed handler,
      CryptoGrant stack f resumed ∧ CryptoReturned r resumed handler ∧
      handler.regs 0 = parseBit verdict ∧
      DispatchHandler a handler signature (btcdFlagArgument flags) ∧
      ∀ fresh, ∃ last out,
        DispatchPublished m i sig hash signature verdict fresh a handler last
          (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
        DispatchOutcome m verdict last out

private theorem dispatchImagesFor {heap : Memory}
    (layout : SigningLayout m tx.body i input sig hash)
    (kept : Core.Heap.Preserved live old 296 m heap) : DispatchImages heap := by
  refine dispatchImagesIn layout.digest ?_ (legacyInstalledIn layout.verifier)
    (checkPlacedIn layout.verifier) kept
  apply layout.verifier.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The ordinary signer resumes the dispatcher with the actual digest,
giving the public selected verdict under every permitted reply. -/
theorem RemovalReached.answerDigest {out : State}
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (caller : ConstructorCaller m tx.body i input sig (Script.payToPubKeyHashScript hash) segments)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 7 = 0)
    (removal : RemovalResult hash signature.data j l n)
    (frame : RemovalScan.Frame hash signature j l)
    (entry : LegacyHashAt m tx.body i hash signature.data method j n v)
    (size : hash.length = 20) (last : signature.data.getLast? = some method)
    (returned : SignerReturned v out c)
    (bytes : ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
      (Script.Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes)
    (fields : ConstructorView m c.mem flags i) :
    DigestAnswer m flags tx i sig hash signature key method
      (keyHashSignature tx i hash signature.data key.data) a r j c := by
  have layout := signingLayout caller
  have nil := reached.noCache route back choice result parser verifier check run
  have site := reached.site route parser ok
  have upper : CheckUpper j.mem c.mem := fun addr n lo hi =>
    (returned.frame.upper addr n lo hi).trans
      (entry.upper _ _ (le_trans (by decide) lo) hi)
  have prior := entry.kept.trans returned.frame.kept
  obtain ⟨sp, bp, thread, _, low, high⟩ := returned.caller
  obtain ⟨h, dispatch⟩ := DispatchCall.resume returned.pc sp bp thread low high
    (dispatchImagesFor layout prior)
    ((upper _ _ (by decide) (by decide)).trans site.pointer)
    ((upper _ _ (by decide) (by decide)).trans site.engine)
    ((upper _ _ (by decide) (by decide)).trans nil)
  have state : DispatchAt j c h := ⟨dispatch, dispatch.upper upper,
    dispatchImagesFor layout (prior.trans dispatch.kept), dispatch.pushed⟩
  obtain ⟨e, select⟩ := state.route
  obtain ⟨f, crypto⟩ := select.invoke state
  have effect := crypto.frame select
  have kept : Core.Heap.Preserved live old 296 m f.mem :=
    (prior.trans dispatch.kept).trans fun _ _ held gap =>
      effect _ _ (outside (by decide) (by decide) held gap)
  have seen : ConstructorView m f.mem flags i := by
    apply fields.after
    intro addr width read
    refine (effect _ _ (read.apart ?_ ?_)).trans (dispatch.frame _ _ (read.apart ?_ ?_))
    all_goals exact separate (by decide) (by decide) (by decide)
  obtain ⟨access, pub, der, msg⟩ := reached.digestInputs route back choice result parser verifier
    seq ok returned.slice bytes state select crypto kept
  have measured := crypto.requestFields pub der seq state select access
  have agrees : ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3) (f.regs 7) (f.regs 6)
      (f.regs 9) (f.regs 10) = keyHashSignature tx i hash signature.data key.data := by
    rw [keyHashSignature_code size last]
    exact ScriptCrypto.verify_reads pub der msg
  refine ⟨h, e, f, state, select, crypto, access, pub, der, msg, measured, agrees, seen,
    caller.embedded seen (transactionKept kept), kept, fun stack => ?_⟩
  obtain ⟨_, base, rem⟩ := reached.path
  have arm := route.route.arm
  rw [ite_eq_left ok] at arm
  obtain ⟨_, _, _, _, _, find, ask, answer, path⟩ := frame
  have fs : h.fsBase = j.fsBase := by
    rw [dispatch.caller.2.2.2.1, returned.frame.fs, entry.call.trace.fsBase,
      removal.removed.fsBase, path.fsBase, answer.caller.2.2.2.2.1,
      ask.caller.2.2.2.1, find.caller.2.2.2.1]
  have before := And.intro fs (((removal.kept.trans entry.call.kept).trans
    returned.frame.kept).trans dispatch.kept)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨resumed, reply⟩ := measured.grant stack
  obtain ⟨handler, ended⟩ := reply.returns crypto select state rem
  have bit := ended.value.trans (reply.value.trans (congrArg parseBit agrees))
  have entered := ended.handlerWith reply crypto select state before rem base arm route.route
    route.copy back.built back.record choice result.run verifier.path parser.path
    ⟨parser.fields.taproot, parser.fields.argument⟩ call
  refine ⟨resumed, handler, reply, ended, bit, entered, fun fresh => ?_⟩
  exact entered.finishWith (btcdFlagArgument_nullFailX86 flags) (btcdFlagArgument_clean flags).2
    call check.loaded ⟨s, run, check.fixed, check.reset⟩ bit layout.digest seq size fresh

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
