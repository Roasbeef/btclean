import BtcLean.Impl.ISA.X86.VerifyUnlockLiteralFrame

/-!
  # The same x86-64 caller at the commitment

  MINIMALDATA is a property of the actual flags on the locking call.
  Recover its saved value separately from the byte cursor and
  from the operation count.

  Checked claims:
  * The saved flag remains clear after the two hash algorithms.
  * The linked interpreter retains its frame and all control words.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

private theorem minimal
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (stack : HashComplete hash signature key ptr address array fresh call result ended)
    (size : hash.length = 20) :
    (readLE ended.mem (sp + 68#64) 4).truncate 32 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨s, lock, _, state, _⟩, request,
    _, _, mem, _, ready, _⟩ := h.prior.prior
  obtain ⟨_, _, _, _, fields, _⟩ := state
  have effects := (digestFrame request mem ready h.prior.path h.frame).extend
    (ripemd := ripemd) (result := result) sha.effects ripe.effects
  obtain ⟨copied, released, after, ⟨returned, _, _, _, base, reserve, transfer, done⟩,
    del, step⟩ := stack.via
  have keep := (done.kept reserve transfer).retained base.release.slots
  have last := del.retained (done.prepared base reserve transfer size).stack
  rw [step.2.2.1, last.2 _ _ (by decide) (by decide) (by decide),
    keep.2 _ _ (by decide) (by decide) (by decide),
    base.release.retained.2 _ _ (by decide) (by decide) (by decide),
    effects.slot _ _ (by decide) (by decide), fields.2.1, lock.call.2.2.2.2.2.2.2.1]
  rfl

/-- All fixed interpreter fields are available after digest publication.
The original interpreter frame supplies a nil reader and an active branch. -/
theorem Writing.literalFrame
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (stack : HashComplete hash signature key ptr address array fresh call result ended)
    (size : hash.length = 20) :
    LiteralFrame hash ended.mem ∧ Eval.Live sp (registers 6) ended.regs ∧
    (readLE ended.mem (sp + 112#64) 4).truncate 32 = -1 ∧
    Core.Output.Header ended.mem (sp + 288#64) 0 0 0 := by
  obtain ⟨old, s, lock, kept⟩ := h.external sha ripe stack
  obtain ⟨r, _, regs, head, script, exit, fields, _, last, main, depth, charged, _, empty⟩ :=
    stack.control
  rw [script] at regs
  exact ⟨⟨⟨sig, signature, key, ptr, address, old, s, lock, kept⟩,
    exit.image, ⟨r, exit.kept⟩, fields.1, depth, charged, minimal h sha ripe stack size,
    last, exit.slot, main.trans head, fields.2.2.2, exit.one, exit.alt, exit.last⟩,
    regs, fields.2.2.1, empty⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
