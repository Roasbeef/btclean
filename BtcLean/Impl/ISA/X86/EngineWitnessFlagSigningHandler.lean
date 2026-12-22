import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningRequest
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchHandler
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSingle

/-!
  # The flagged x86-64 verifier returns to CHECKSIG

  Missing-output SINGLE supplies the digest for the selected signature.
  The verifier reads all three arguments and returns to the original
  opcode handler through its four measured epilogues.

  Checked claims:
  * Every permitted service frame returns the independent Boolean.
  * The handler retains its original engine, link and flag word.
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

/-- Every choice of verifier scratch yields the same signature decision
in the actual CHECKSIG caller after the four checked returns. -/
theorem RemovalReached.handler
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
    {cutState requestState : State} (cut : SigningCut v cutState 75)
    (request : SingleRequest cutState requestState) (grant : SingleGrant scratch requestState g)
    (size : hash.length = 20) (last : signature.data.getLast? = some method)
    (single : Script.Sighash.isSingle method.toUInt32 = true)
    (missing : tx.body.outputs.val.length ≤ i)
    (returned : SingleReturned g c) (fields : ConstructorView m c.mem flags i) :
    ∃ h e f, DispatchAt j c h ∧ SelectorAt h e ∧ CryptoAt h e f ∧
      CryptoAccess f ∧ CryptoInputs signature key f ∧ CryptoRequest f ∧
      ScriptCrypto.verify f.mem (f.regs 0) (f.regs 3) (f.regs 7) (f.regs 6) (f.regs 9) (f.regs 10) =
        keyHashSignature tx i hash signature.data key.data ∧
      ConstructorView m f.mem flags i ∧ TxFixture.BodyAt f.mem (window 0 + 8) i tx.body ∧
      Core.Heap.Preserved live old 296 m f.mem ∧
      ∀ stack, ∃ resumed handler, CryptoGrant stack f resumed ∧ CryptoReturned r resumed handler ∧
        handler.regs 0 = parseBit (keyHashSignature tx i hash signature.data key.data) ∧
        DispatchHandler a handler signature (btcdFlagArgument flags) := by
  obtain ⟨h, e, f, state, select, crypto, access, args, measured, agrees, seen, embedded, kept⟩ :=
    reached.request route back choice result parser verifier check run caller seq ok
      entry cut request grant size last single missing returned fields
  refine ⟨h, e, f, state, select, crypto, access, args, measured, agrees, seen, embedded, kept,
    fun stack => ?_⟩
  obtain ⟨_, base, rem⟩ := reached.path
  have arm := route.route.arm
  rw [ite_eq_left ok] at arm
  obtain ⟨_, _, _, _, _, find, ask, answer, path⟩ := frame
  have before := state.before find ask answer path removal entry cut request grant returned
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨resumed, reply⟩ := measured.grant stack
  obtain ⟨handler, ended⟩ := reply.returns crypto select state rem
  have bit := ended.value.trans (reply.value.trans (congrArg parseBit agrees))
  exact ⟨resumed, handler, reply, ended, bit,
    ended.handlerWith reply crypto select state before rem base arm route.route route.copy
      back.built back.record choice result.run verifier.path parser.path
      ⟨parser.fields.taproot, parser.fields.argument⟩ call⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
