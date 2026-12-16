import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictRequest
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictLinks
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictClear

/-!
  # RV64 normal and cleared compact requests

  Both width checks and the compact response can select the
  same clearing code. Each transition preserves the original
  signature object and the saved registers.

  Checked claims:
  * The filled request reads both measured slots.
  * A failed scalar range check takes the same clearing path as excessive width.
  * The reset request reads all 64 cleared bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

open Core.SecpParse (Pair32 Faithful keyCode compactField_value)
variable {sig : Nat → Nat → Vector UInt8 64} {out j k l n o : State} {ok : Bool}

open Core.SecpParse (CompactResult compactResult compactCode compactBody compactField_length
  retained_bound reset_digits)
variable {reset : Bool} {z y : State}

/-- A width failure or a compact range failure reaches the clearing
stores with the original operands and saved words. -/
def Clears (a e : State) : Prop :=
  ∃ z, CheckedTrace permissions e z ∧ z.pc = coreRV64ParseDerLaxBase + 350 ∧
    PairHeld a.regs z.regs ∧ DerSaved a.regs z.mem ∧ DerWrites a.mem z.mem

/-- Two fitting significant payloads fill two 32-byte compact fields,
including when one of the payloads is empty. -/
theorem fitsPair (fit : left.length ≤ 32 ∧ right.length ≤ 32) :
    Pair32 (compactBody left right) (compactField left) (compactField right) :=
  ⟨compactField_length fit.1, compactField_length fit.2, rfl⟩

/-- Either wide branch is already at the clearing block. -/
theorem Staged.toClear (state : Staged left right pad skip a d e)
    (wide : ¬ (left.length ≤ 32 ∧ right.length ≤ 32)) : Clears a e := by
  have ready := state.ready
  rw [ite_eq_right wide] at ready
  exact ⟨e, .refl, ready, state.held, state.saved, state.frame⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual filled temporary and both read spans reach the normal
compact service whenever the two significant lengths fit. -/
theorem Staged.filled (state : Staged left right pad skip a d e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (fit : left.length ≤ 32 ∧ right.length ≤ 32) :
    ∃ f, Request false (compactField left) (compactField right) a e f := by
  have ready := state.ready
  rw [ite_eq_left fit] at ready
  have image := (h.writesBelow (der.scratch.trans state.frame.scratch)).image
    start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨f, path, pc, link, ctx, dst, src, held, mem⟩ :=
    filledCall mapped ex state.held ready.2.1 (image.context size).2.1
  rw [← ready.1] at path
  exact ⟨f, request (image.trace path) size path pc link ctx dst src held (mem.symm ▸ state.saved)
    (mem.symm ▸ state.frame) (fitsPair fit).split.1 (mem.symm ▸ ready.2.2)⟩

/-- Every out-of-range compact reply returns zero and takes the
linked branch to the clearing code, keeping the original pointers. -/
theorem Request.failed (call : Request false left right a e f)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (pair : Pair32 body left right)
    (bad : ¬ (natOfBytes left < groupOrder ∧ natOfBytes right < groupOrder))
    (reply : PairReply sig f g) : Clears a g := by
  obtain ⟨code, bytes, ok, post⟩ := reply
  rw [call.input pair] at ok
  obtain ⟨rfl, rfl⟩ := (pair.compact_overflow bad).1.mp ok
  have frame := call.frame.trans (post.derWrites call.held.1.1 call.dest)
  have image := (h.writesBelow (der.scratch.trans frame.scratch)).image start.memory.inputs.image
  have old := post.derSaved call.held.1.1 call.dest call.saved
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨z, path, pc, held, mem⟩ := declined mapped ex (call.held.after post.kept) post.result
  have link : g.pc = coreRV64ParseDerLaxBase + 564 :=
    post.link.trans call.request.saved.1
  rw [← link] at path
  exact ⟨z, path, pc, held, mem.symm ▸ old, mem.symm ▸ frame⟩

/-- The same reset call follows both width failures and range failures.
The request reads the 64 zeros written by the clearing code. -/
theorem Clears.filled (state : Clears a e)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) :
    ∃ f, Request true (compactField []) (compactField []) a e f := by
  obtain ⟨z, prior, atClear, before, old, frame⟩ := state
  have image := (h.writesBelow (der.scratch.trans frame.scratch)).image start.memory.inputs.image
  obtain ⟨mapped, ex⟩ := (image.pubKey size).2.2
  obtain ⟨f, path, pc, link, ctx, dst, src, held, mem⟩ :=
    clearCall mapped ex before (image.context size).2.1
  rw [← atClear] at path
  exact ⟨f, request (image.trace path) size (prior.trans path) pc link ctx dst src held
    (mem.symm ▸ clearSaved old) (mem.symm ▸ frame.trans (clearWrites _))
    rfl (mem.symm ▸ clearSource _)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
