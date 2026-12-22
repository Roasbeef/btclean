import BtcLean.Impl.ISA.X86.EngineWitnessFlagRoute
import BtcLean.Impl.ISA.X86.EngineWitnessRemovalFrame

/-!
  # The flagged x86-64 call to removeSignature

  A nil parser error selects the legacy verifier. Its linked wrapper
  dispatches to the base method, which passes the entire signature
  to removeSignature. This slice includes the hash type byte.

  Checked claims:
  * The original flag word and input fields survive both new frames.
  * The measured script and signature determine the independent
    legacy script code. The execution is at the removal helper entry.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside)
open X86.NewEngine X86.Execute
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
  path : ∃ x, LegacyMethod r x ∧ RemovalEntry r x j
  /-- All six loaded slice words are the original parser and script arguments. -/
  inputs : RemovalInputs p j hash signature
  /-- The measured operands specify the signing script for this spend. -/
  code : Script.findAndDelete (ShaReply.argument j.mem (j.regs 0) (j.regs 3))
      (Script.pushEncoding (ShaReply.argument j.mem (j.regs 7) (j.regs 6))) =
    keyHashCode hash signature.data
  /-- The input index, original flag word and transaction header survive. -/
  fields : ConstructorView m j.mem flags i
  /-- The protected caller and live program remain intact. -/
  kept : Core.Heap.Preserved live old 296 m j.mem

/-- The signature bytes stay readable at the original address across
the parser return, both verifier copies and the real wrapper call. -/
theorem HandlerRoute.fullSignature
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (seq : PushSequence sig [signature, key]) :
    ParserSlice r.mem (p.regs 7) (p.regs 6) signature.data := by
  have keep := back.built.through back.record choice result.run
  have away {base : Word} {n : Nat} (gap : DisjointRead base n 0xc000 1050) :=
    (parser.separatedAt verifier seq gap).2
  have full := parser.sigBytes
  refine ⟨full.1, full.2.1, ?_, full.2.2.2⟩
  intro k hk
  rw [route.route.frame.byte (away (separate (by decide) (by decide) (by decide))) hk,
    route.copy.frame.byte (away (separate (by decide) (by decide) (by decide))) hk,
    keep.byte (away (separate (by decide) (by decide) (by decide))) hk]
  exact full.2.2.1 k hk

/-- The active receiver's tag selects a checked base-method call.
The actual removal operands are the locking script and full signature. -/
theorem HandlerRoute.remove
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (images : Segment.Installed m legacyImages)
    (digest : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20)
    (ok : q.regs 7 = 0) :
    ∃ j, RemovalReached m flags i hash signature p r j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  have links := route.copy.linksWith back.built back.record choice result.run verifier.path
    parser.path call
  obtain ⟨x, base⟩ := route.route.baseWith route.copy back.built back.record choice result.run
    parser.guard (parser.code 5 rfl) links.2.2.2 ok
  have arm := route.route.arm
  rw [ite_eq_left ok] at arm
  obtain ⟨j, invoke⟩ := base.removal arm images (route.kept.trans base.kept)
  have ctx := (installedInputs seq size digest).2
  have cap : (p.regs 6).toNat ≤ (p.regs 8).toNat := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, capacity⟩ := parser.path.2.1
    obtain ⟨_, _, _, _, _, limit⟩ := verifier.words
    rw [parser.sigBytes.1, capacity, limit]
    exact seq.signatureSpace
  have full := route.fullSignature back choice result parser verifier seq
  have gap := (parser.separatedAt (atAddr := removalSP) (count := 200) verifier seq
    (separate (by decide) (by decide) (by decide))).2
  have inputs := invoke.inputsWith base arm (route.payload ok).2.2 full gap cap
    (fun k hk => (route.kept.byte ctx.backing ctx.outside.1 hk).trans (ctx.contents k hk)) size
  have frame := invoke.frame base
  refine ⟨j, ⟨x, base, invoke⟩, inputs, inputs.code size, ?_, route.kept.trans ?_⟩
  · apply route.fields.after
    intro addr n read
    exact frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))
  exact fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
