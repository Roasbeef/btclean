import BtcLean.Impl.ISA.RV64.EngineWitnessDerConstructor
import BtcLean.Impl.ISA.RV64.EngineWitnessSigOrigin

/-!
  # The RV64 CHECKSIG copies on DER failure

  Even on an error the handler moves the full verifier record twice
  before testing the interface tag. The conversions and frame writes
  must leave the dispatcher, Step and Execute frames intact.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * CHECKSIG takes its error branch with the same three-word box.
  * The handler still has its caller and original dispatch link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)

variable {fault : DerFailure} {b d q : State} {sig h : List UInt8}

/-- The handler copies the returned object and selects the error
branch, retaining the original caller and box. -/
structure DerCopied (m : Memory) (fault : DerFailure) (signature : Script.Token)
    (a d q : State) : Prop where
  /-- The measured loops and test begin at the constructor's RET. -/
  copy : Copied signature d q
  /-- The branch sees the script error and its boxed payload. -/
  pair : q.regs 13 = btcdRV64ErrorITabBase ∧ q.regs 14 = window 5
  /-- The copied verifier does not overlap the converted object. -/
  fields : ErrorAt q.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2
  /-- The original input bytes and executable ranges survive. -/
  kept : Core.Heap.Preserved live old 296 m q.mem
  /-- The original goroutine's stack guard is available to the allocator. -/
  guard : readLE q.mem (0x6000 + 16) 8 = 0x7000
  /-- The earlier Step, Execute loop and public method frames are unchanged. -/
  higher : HashKept a.mem q.mem
  /-- The handler's scratch lies below the saved dispatch link. -/
  outer : readLE q.mem (dispatchBase old) 8 = readLE a.mem (dispatchBase old) 8
  /-- The active handler still holds the original dispatch return address. -/
  dispatch : readLE q.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760

/-- The verifier's two stack copies precede the checked branch
on the nonnil error tag. -/
theorem DerConstructed.copiesWithFrame (built : DerConstructed m fault t b d)
    (parser : SignatureParserFrame m flags i signature s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (route : RouteCode m) : ∃ q, DerCopied m fault signature a d q := by
  have moved := built.frame
  have init := parser.path.frame
  have guard : readLE d.mem (0x6000 + 16) 8 = 0x7000 :=
    (moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans parser.guard
  have start := verifier.path.savedCaller
  have vm : readLE d.mem (checkSigSP + 1096) 8 = window 0 :=
    (moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((init _ _ (separate (by decide) (by decide) (by decide))).trans start.1)
  have len : readLE d.mem (checkSigSP + 360) 8 = word signature.data.length :=
    (moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((init _ _ (separate (by decide) (by decide) (by decide))).trans start.2)
  have code := route.handler.after built.kept
  obtain ⟨image, ex, span, gap⟩ := code
  have safe : DisjointRead checkSigSP 1104 btcdRV64OpcodeCheckSigBase
      btcdRV64OpcodeCheckSig.size := outside (by decide) (by decide) span gap
  have read : Span permissions.readable checkSigSP 1104 := readable (by decide)
  have write : Span permissions.writable checkSigSP 1104 := writable (by decide) (by decide)
  have top : d.regs 2 = checkSigSP := built.built.2.2.2.1
  obtain ⟨j, first, pc, mem, regs⟩ :=
    moveVerifier false image ex safe read write (by decide) built.built.2.1 top
  obtain ⟨k, last, next, heap, rest⟩ :=
    moveVerifier true (first.mapped image ex.2) ex safe read write (by decide)
      pc (regs.1.trans top)
  have path : CheckedTrace permissions d k := first.trans last
  change k.pc = btcdRV64OpcodeCheckSigBase + 1964 at next
  have saved := regs.trans rest
  obtain ⟨q, test, branch, same, stack, thread, engine, n, err, data⟩ :=
    inspectInterface (path.mapped image ex.2) ex read (by decide) (saved.1.trans top)
  rw [← next] at test
  rw [mem] at heap
  change k.mem = verifierMoves d.mem at heap
  rw [heap, (verifierMoves_saved _).1, vm] at engine
  rw [heap, (verifierMoves_saved _).2, len] at n
  have copy : Copied signature d q :=
    ⟨path.trans test, by rw [err, branch], same.trans heap,
      ⟨stack, thread.trans (saved.2.1.trans built.thread)⟩, ⟨engine, n⟩,
      err.trans saved.2.2.2.1, data.trans saved.2.2.2.2.1⟩
  have before : Before (prior 2) 5 := fun _ h => lt_of_lt_of_le h (by decide)
  have box := before.allocate (n := 24) (by decide) (by decide)
  have retain : SigRetained t.mem d.mem := fun x n held gap =>
    moved x n (fun j hj => le_trans (by decide) (gap j hj)) (box.apart held)
  obtain ⟨_, pops, base⟩ := verifier.path.locals
  have seen := base.trans (.frame init (by decide) (by decide))
  have final := SigLocals.frame copy.frame (by decide) (by decide)
  have keep := (seen.retained.trans retain).trans final.retained
  have higher := pops.higher keep
  refine ⟨q, copy, ⟨copy.error.1.trans built.pair.1, copy.error.2.trans built.pair.2⟩,
    built.fields.after copy.frame (separate (by decide) (by decide) (by decide)),
    built.kept.trans copy.kept,
    (copy.frame _ _ (separate (by decide) (by decide) (by decide))).trans guard, higher,
    (keep.read _ _ (by decide) (by decide)).trans pops.dispatch, ?_⟩
  exact (copy.frame _ _ (separate (by decide) (by decide) (by decide))).trans built.dispatch

/-- Only the two stack records change before the handler tests the
actual returned interface and selects the non-nil branch. -/
theorem DerConstructed.copies (built : DerConstructed m fault t b d)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (route : RouteCode m) : ∃ q, DerCopied m fault signature a d q :=
  built.copiesWithFrame parser.signatureFrame verifier route

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
