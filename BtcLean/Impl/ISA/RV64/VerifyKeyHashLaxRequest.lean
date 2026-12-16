import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxStage
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictThrough

/-!
  # The reached RV64 compact request

  Checked claims:
  * Both normal branches supply the actual two slots, service arguments and return link.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

open Core.SecpParse (shortContent LaxFields compactField keptDigits Faithful)
open BtcLean.Impl.ISA.TokenizerImages
open Short (Args EmptySlot)
open Strict (Route Transfer)
variable
  {ptr address array : Word} {hash signature key left right : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g v w z : State} {pad skip : Nat}

open VerifySequenceFixture (access)
open Strict (Request resumeAt fitsPair)

/-- The two normal paths supply the same real arguments and compact
parser link. An empty upper field selects its own context load. -/
theorem filledCall {empty : Prop} [Decidable empty]
    (image : Linked m) (held : PairHeld r q) (flag : q 8 = 0)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions
      ⟨coreRV64ParseDerLaxBase + (if empty then 614 else 550), q, m⟩ (fun t =>
      t.pc = coreRV64SecpParseCompactBase ∧ t.regs 1 = coreRV64ParseDerLaxBase + 564 ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧ t.regs 12 = derInput ∧
      PairHeld r t.regs ∧ t.mem = m) := by
  obtain ⟨mapped, ex⟩ := image
  by_cases nil : empty
  · rw [ite_eq_left nil]
    rv_window mapped ex
    rw [held.2.2.2.1, slot]
    refine ⟨access (by decide), ?_⟩
    rv_window mapped ex
    exact ⟨_, .refl, rfl, rfl, rfl, held.2.2.1, held.2.2.2.2, held, rfl⟩
  rw [ite_eq_right nil]
  exact Strict.filledCall mapped ex held flag slot

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two fitting slots reach a checked compact request with their
right-aligned bytes and all earlier saved words. -/
theorem Staged.filled (state : Staged left right skip a d e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (fit : left.length ≤ 32 ∧ right.length ≤ 32) :
    ∃ f, Request false (compactField left) (compactField right) a e f := by
  have ready := state.ready
  rw [ite_eq_left fit] at ready
  have image := (h.writesBelow (der.scratch.trans state.frame.scratch)).image
    start.memory.inputs.image
  obtain ⟨f, path, pc, link, ctx, dst, src, held, mem⟩ :=
    filledCall (empty := skip + right.length = 0) (image.pubKey size).2.2
      state.held ready.2.1 (image.context size).2.1
  rw [← ready.1] at path
  exact ⟨f, Strict.request (image.trace path) size path pc link ctx dst src held
    (mem.symm ▸ state.saved) (mem.symm ▸ state.frame) (fitsPair fit).split.1 (mem.symm ▸ ready.2.2)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
