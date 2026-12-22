import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningHandler
import BtcLean.Impl.ISA.X86.EngineWitnessFlagTerminal
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchOutcome

/-!
  # The flagged x86-64 Execute return for missing-output SINGLE

  The measured verifier result selects either the allocated byte or
  the nil slice. The public caller observes the same Boolean after the
  final pop, including the error conversion on the negative branch.

  Checked claims:
  * The original call and all three scratch choices stay linked.
  * Both outcomes retire the measured return and leave depth zero.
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

/-- Missing-output SINGLE returns the selected Script verdict through
the public Execute epilogue. Every other mode retains the signing cut. -/
def SigningExecuted (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8) (verdict : Bool)
    (a r j v : State) : Prop :=
  if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    ∃ start request, SigningCut v start 75 ∧ SingleRequest start request ∧
      ∀ scratch, ∃ grant c, SingleGrant scratch request grant ∧ SingleReturned grant c ∧
        ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
          (Script.Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
        ConstructorView m c.mem flags i ∧ TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
        Core.Heap.Preserved live old 296 m c.mem ∧
        ∃ h e f, DispatchAt j c h ∧ SelectorAt h e ∧ CryptoAt h e f ∧
          CryptoAccess f ∧ CryptoInputs signature key f ∧ CryptoRequest f ∧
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
  else SigningBranch m flags tx i hash signature method v

/-- Each permitted digest, verifier and result allocation reply
leads to the selected Boolean when SINGLE has no matching output.
The other modes still reach their measured script filter. -/
theorem RemovalReached.execute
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
    (mode : SigningBranch m flags tx i hash signature method v)
    {verdict : Bool} (agrees : verdict = keyHashSignature tx i hash signature.data key.data) :
    SigningExecuted m flags tx i sig hash signature key method verdict a r j v := by
  rw [agrees]
  unfold SigningExecuted
  split
  next missing =>
    rw [SigningBranch, ite_eq_left missing] at mode
    obtain ⟨start, request, cut, ask, go⟩ := mode
    refine ⟨start, request, cut, ask, fun scratch => ?_⟩
    obtain ⟨grant, hashed, answer, returned, bytes, seen, embedded, kept⟩ := go scratch
    have images := (installed caller.loader.valid
      (caller.loader.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21))
      caller.loader.sigSmall caller.loader.pkSmall caller.installed).2.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
    obtain ⟨h, e, f, state, select, crypto, access, args, measured,
      decision, view, body, saved, respond⟩ :=
      reached.handler route back choice result parser verifier check run caller seq ok
        removal frame entry cut ask answer size last missing.1 missing.2 returned seen
    refine ⟨grant, hashed, answer, returned, bytes, seen, embedded, kept,
      h, e, f, state, select, crypto, access, args, measured, decision, view, body, saved,
      fun stack => ?_⟩
    obtain ⟨resumed, handler, reply, ended, bit, entered⟩ := respond stack
    refine ⟨resumed, handler, reply, ended, bit, entered, fun fresh => ?_⟩
    exact entered.finishWith (btcdFlagArgument_nullFailX86 flags) (btcdFlagArgument_clean flags).2
      call check.loaded ⟨s, run, check.fixed, check.reset⟩ bit images seq size fresh
  next => exact mode

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
