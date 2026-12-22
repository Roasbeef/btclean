import BtcLean.Impl.ISA.RV64.EngineWitnessFlagRoute
import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyRemoval

/-!
  # The flagged RV64 call to removeSignature

  A nil parser error selects the legacy verifier. Its linked wrapper
  dispatches to the base method, which passes the entire signature
  to removeSignature. This slice includes the hash type byte.

  Checked claims:
  * The original flag word and input fields survive both new frames.
  * The measured script and signature determine the independent
    legacy script code. The execution is at the removal helper entry.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

/-- The checked two-call path reaches the original removal helper
with the full signature, the unchanged program and the selected engine. -/
structure RemovalReached (m : Memory) (flags : Script.Flags) (i : Nat) (hash : List UInt8)
    (signature : Script.Token) (p r j : State) : Prop where
  /-- The wrapper and base calls run through their measured prologues. -/
  path : ∃ x, LegacyMethod r x ∧ RemovalCall m hash signature p x j
  /-- The measured operands specify the signing script for this spend. -/
  code : Script.findAndDelete (ShaReply.argument j.mem (j.regs 10) (j.regs 11))
      (Script.pushEncoding (ShaReply.argument j.mem (j.regs 13) (j.regs 14))) =
    keyHashCode hash signature.data
  /-- The input index, original flag word and transaction header survive. -/
  fields : ConstructorView m j.mem flags i
  /-- The protected caller and live program remain intact. -/
  kept : Core.Heap.Preserved live old 296 m j.mem

/-- The active receiver's tag selects a checked base-method call.
The actual removal operands are the locking script and full signature. -/
theorem HandlerRoute.remove
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p w y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (images : Segment.Installed m legacyImages)
    (digest : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20)
    (ok : q.regs 13 = 0) :
    ∃ j, RemovalReached m flags i hash signature p r j := by
  have links := route.copy.linksWith back.built back.record choice result.run verifier.path
    parser.path
  obtain ⟨x, base⟩ := route.route.baseWith route.copy back.built back.record choice result.run
    parser.guard (parser.code 8 rfl) links.1 ok
  have arm := route.route.arm
  rw [ite_eq_left ok] at arm
  have ctx := (lockingContextIn size digest).2
  have cap : (p.regs 14).toNat ≤ (p.regs 15).toNat := by
    obtain ⟨_, _, _, _, _, _, _, capacity⟩ := parser.path.args
    rw [parser.sigBytes.1, capacity, verifier.path.signatureWords.2.2]
    exact seq.signatureSpace
  obtain ⟨j, invoke⟩ := base.removalWith arm (route.payload ok) parser.sigBytes cap
    (fun k hk => (route.kept.byte ctx.backing ctx.outside.1 hk).trans (ctx.contents k hk))
    route.kept images size
  refine ⟨j, ⟨x, base, invoke⟩, invoke.codeOfInputs size, ?_,
    route.kept.trans (base.kept.trans invoke.kept)⟩
  apply route.fields.after
  intro addr n read
  refine (invoke.frame _ _ (read.apart ?_ ?_)).trans (base.frame _ _ (read.apart ?_ ?_))
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
