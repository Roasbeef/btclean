import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningReturned
import BtcLean.Impl.ISA.X86.EngineWitnessFlagOrdinarySelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagDigestObserved

/-!
  # The x86-64 signing call and its observed verifier

  The unmatched SINGLE branch and the ordinary serializer both return
  the digest for the same signature method to the measured verifier.

  Checked claims:
  * Each signing call reaches the public verdict through the selected branch.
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

/-- The measured signing call either returns the historical SINGLE
constant or hashes the transaction. Both routes feed the same verifier. -/
def SigningObserved (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8) (ok : Bool)
    (a r j v out : State) : Prop :=
  ∃ c,
    (if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
      ∃ start request grant, SigningCut v start 75 ∧ SingleRequest start request ∧
        SingleGrant m request grant ∧ SingleReturned grant c ∧
        ShaReply.argument c.mem (c.regs 0) (c.regs 3) =
          (Script.Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes ∧
        ConstructorView m c.mem flags i ∧ TxFixture.BodyAt c.mem (window 0 + 8) i tx.body ∧
        Core.Heap.Preserved live old 296 m c.mem
    else OrdinarySelected m flags tx i hash signature method v c) ∧
    DigestObserved m flags tx i sig hash signature key method ok a r j c out

/-- Every measured signing route supplies a concrete verifier call and
the public Execute verdict on the same frame. -/
theorem SigningReturned.observe {key : Token} {ok : Bool} {r : State}
    (run : SigningReturned m flags tx i sig hash signature key method ok a r j v) :
    ∃ out, SigningObserved m flags tx i sig hash signature key method ok a r j v out ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = ok := by
  unfold SigningReturned at run
  by_cases missing : Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i
  · rw [ite_eq_left missing, SigningExecuted, ite_eq_left missing] at run
    obtain ⟨start, request, cut, ask, grants⟩ := run
    obtain ⟨grant, c, issued, returned, bytes, view, body, kept, replies⟩ := grants m
    have answer : DigestAnswer m flags tx i sig hash signature key method ok a r j c := by
      unfold DigestAnswer
      rw [Script.Sighash.legacy_single_bug _ _ missing.1 missing.2]
      obtain ⟨h, e, f, dispatch, select, call, access, ⟨pub, sigBytes, digest⟩, rest⟩ := replies
      exact ⟨h, e, f, dispatch, select, call, access, pub, sigBytes, digest, rest⟩
    obtain ⟨out, observed, pc, bit⟩ := answer.observe
    refine ⟨out, ⟨c, ?_, observed⟩, pc, bit⟩
    rw [ite_eq_left missing]
    exact ⟨start, request, grant, cut, ask, issued, returned, bytes, view, body, kept⟩
  rw [ite_eq_right missing] at run
  obtain ⟨c, path, answer⟩ := run.select
  obtain ⟨out, observed, pc, bit⟩ := answer.observe
  refine ⟨out, ⟨c, ?_, observed⟩, pc, bit⟩
  rw [ite_eq_right missing]
  exact path

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
