import BtcLean.Impl.ISA.X86.EngineWitnessFlagDigestAnswer

/-!
  # The x86-64 verifier and its public return

  The verifier consumes the measured digest. Both the return from the
  crypto service and the final stack write use the installed image.

  Checked claims:
  * The error interface at the original caller reports the verifier verdict.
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

/-- The verifier receives the original key and signature body with the
computed signing digest. Its reply reaches the named public caller. -/
def DigestObserved (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8)
    (verdict : Bool) (a r j c out : State) : Prop :=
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
    ∃ resumed handler,
      CryptoGrant m f resumed ∧ CryptoReturned r resumed handler ∧
      handler.regs 0 = parseBit verdict ∧
      DispatchHandler a handler signature (btcdFlagArgument flags) ∧
      ∃ last,
        DispatchPublished m i sig hash signature verdict m a handler last
          (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
        DispatchOutcome m verdict last out

/-- The selected verifier and stack replies return the Script bit at
the public Execute caller. -/
theorem DigestAnswer.observe {key : Token} {ok : Bool} {r c : State}
    (run : DigestAnswer m flags tx i sig hash signature key method ok a r j c) :
    ∃ out, DigestObserved m flags tx i sig hash signature key method ok a r j c out ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = ok := by
  obtain ⟨h, e, f, dispatch, select, call, access, pub, sigBytes, digest, request,
    reply, view, body, kept, answers⟩ := run
  obtain ⟨resumed, handler, grant, back, bit, held, returns⟩ := answers m
  obtain ⟨last, out, publish, observed⟩ := returns m
  have ⟨_, _, _, _, result, verdict, _⟩ := observed
  have pc : out.pc = 0x5000 := by
    unfold DispatchResult at result
    split at result <;> exact result.1
  exact ⟨out, ⟨h, e, f, dispatch, select, call, access, pub, sigBytes, digest, request,
    reply, view, body, kept, resumed, handler, grant, back, bit, held, last, publish, observed⟩,
    pc, verdict⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
