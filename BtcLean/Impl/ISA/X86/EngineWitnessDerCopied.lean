import BtcLean.Impl.ISA.X86.EngineWitnessDerConstructor
import BtcLean.Impl.ISA.X86.EngineWitnessSigOrigin

/-!
  # The x86-64 CHECKSIG copies on DER failure

  Even on an error the handler moves the full verifier record twice
  before testing the interface tag. The conversions and frame writes
  must leave the dispatcher, Step and Execute frames intact.

  Checked claims:
  * CHECKSIG takes its error branch with the same three-word box.
  * The handler still has its caller and original dispatch link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)
open RV64.EngineWitness (Before prior)

variable {fault : DerFailure} {b d q : State} {sig h : List UInt8}

/-- The handler copies the returned object and selects the error
branch, retaining the original caller and box. -/
structure DerCopied (m : Memory) (fault : DerFailure) (signature : Script.Token)
    (a d q : State) : Prop where
  /-- The measured loops and test begin at the constructor's RET. -/
  copy : Copied signature d q
  /-- The branch sees the script error and its boxed payload. -/
  pair : q.regs 7 = btcdAMD64ErrorITabBase ∧ q.regs 6 = window 5
  /-- The copied verifier does not overlap the converted object. -/
  fields : ErrorAt q.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2
  /-- The original input bytes and executable ranges survive. -/
  kept : Core.Heap.Preserved live old 296 m q.mem
  /-- The original goroutine's stack guard is available to the allocator. -/
  guard : readLE q.mem (0x6000 + 16) 8 = 0x7000
  /-- The earlier Step, Execute loop and public method frames are unchanged. -/
  higher : EqualKept a.mem q.mem
  /-- The saved base pointer belongs to this CHECKSIG invocation. -/
  saved : readLE q.mem (resultSP + 1048) 8 = a.regs 5
  /-- The thread-local base remains the one received by the handler. -/
  tls : q.fsBase = a.fsBase
  /-- The active handler still holds the original dispatch return address. -/
  dispatch : readLE q.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543

/-- The restored parser frame and CHECKSIG call give the handler its
original stack and the returned DER error. -/
theorem DerConstructed.copiesWithFrame (built : DerConstructed m fault t b d)
    (parser : ParserReturnFrame m flags i signature s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (call : CheckSigCall m sig h signature key z a)
    (route : RouteCode m) : ∃ q, DerCopied m fault signature a d q := by
  have moved := built.frame
  have init := parser.path.2.2
  have guard : readLE d.mem (0x6000 + 16) 8 = 0x7000 :=
    (moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans parser.guard
  have start := BaseVerifier.savedCallerWith verifier.path call
  have vm : readLE d.mem (resultSP + 1096) 8 = window 0 :=
    (moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((init _ _ (separate (by decide) (by decide) (by decide))).trans start.1)
  have len : readLE d.mem (resultSP + 352) 8 = word signature.data.length :=
    (moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((init _ _ (separate (by decide) (by decide) (by decide))).trans start.2.1)
  have code := route.handler.after built.kept
  obtain ⟨q, path, pc, heap, tls, stack, bp, g, low, high, engine, n, tag, data⟩ :=
    copiedResult (s := d) (p := permissions) (sp := resultSP) code.1 code.2.1 built.built.pc
      built.built.stack.1 (readable (by decide)) (writable (by decide) (by decide))
  have copy : Copied signature d q :=
    ⟨path, by rw [tag, pc], heap, ⟨stack, bp, g.trans built.thread, tls,
      low.trans built.built.abi.2.2.1, high.trans built.built.abi.2.2.2⟩,
      ⟨engine.trans vm, n.trans len⟩, tag, data⟩
  have before : Before (prior 2) 5 := fun _ h => lt_of_lt_of_le h (by decide)
  have box := before.allocate (n := 24) (by decide) (by decide)
  have retain : SigLocals t.mem d.mem := fun x n held gap =>
    moved x n (fun j hj => le_trans (by decide) (gap j hj)) (box.apart held)
  obtain ⟨_, pops, base⟩ := verifier.path
  have setup := SigLocals.frame (baseFrame base) (by decide) (by decide)
  have seen := setup.trans (.frame init (by decide) (by decide))
  have complete := (seen.trans retain).trans (.frame copy.frame (by decide) (by decide))
  have higher : EqualKept a.mem q.mem := fun x n held gap depth =>
    (complete _ _ held gap).trans
      (pops.path.keep (gap.storeField (checkFrame.toNat - 0x7000) 1400 (by decide)) depth)
  refine ⟨q, copy, ⟨copy.error.1.trans built.pair.1, copy.error.2.trans built.pair.2⟩,
    built.fields.after copy.frame (separate (by decide) (by decide) (by decide)),
    built.kept.trans copy.kept,
    (copy.frame _ _ (separate (by decide) (by decide) (by decide))).trans guard, higher, ?_, ?_, ?_⟩
  · exact (copy.frame _ _ (separate (by decide) (by decide) (by decide))).trans
      ((moved _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))).trans
        ((init _ _ (separate (by decide) (by decide) (by decide))).trans start.2.2.1))
  · obtain ⟨_, _, _, _, _, _, fs, _, _, second⟩ := pops.path
    rw [tls, built.tls, parser.path.2.1.2.1, base.frame.2.2.2.1, second.2.2.2.2.2.1, fs]
  exact (copy.frame _ _ (separate (by decide) (by decide) (by decide))).trans
    ((moved _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      ((init _ _ (separate (by decide) (by decide) (by decide))).trans start.2.2.2))

/-- Only the two stack records change before the handler tests the
actual returned interface and selects the non-nil branch. -/
theorem DerConstructed.copies (built : DerConstructed m fault t b d)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (call : CheckSigCall m sig h signature key z a)
    (route : RouteCode m) : ∃ q, DerCopied m fault signature a d q := by
  exact built.copiesWithFrame parser.returnFrame verifier call route

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
