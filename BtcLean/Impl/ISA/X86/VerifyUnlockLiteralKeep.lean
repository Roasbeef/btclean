import BtcLean.Impl.ISA.X86.VerifyUnlockHashComplete

/-!
  # The x86-64 locking script and images after HASH160

  The interpreter reads the commitment from the same script as the
  preceding two opcodes. The two calls, hash services, allocation
  and release retain external reads across that prefix.

  Checked claims:
  * External reads agree with the locking interpreter entry.
  * These reads include the script object, guard and executable text.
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

/-- A protected caller range also lies outside all crypto scratch. -/
def External (a : Word) (n : Nat) : Prop :=
  Protected live low sp (registers 9) a n ∧ DisjointRead (scratchAt (sp - 8)) 4104 a n

/-- The complete suffix of the hash handler preserves each external
read, even when the same heap address is released and reused. -/
theorem HashComplete.external
    (h : HashComplete hash signature key ptr address array fresh call result ended)
    (safe : External a n) : readLE ended.mem a n = readLE result.mem a n := by
  obtain ⟨copied, released, after, ⟨returned, request, alloc, stub, base, reserve, transfer, done⟩,
    del, step⟩ := h.via
  have link : DisjointRead (sp - 8) 8 a n := safe.2.storeField 4096 8 (by decide)
  have frame := safe.1.2.2.1
  have head : DisjointRead (sp + 1992#64) 8 a n := frame.storeField 1992 8 (by decide)
  have slot := ((base.stack.apart safe.1.1).field 48 24 (by decide)).flip.storeField 8 8
    (by decide)
  rw [step.2.2.1, del.readAt link (frame.storeField 56 8 (by decide)) head slot,
    (done.kept reserve transfer).low base.release.slots safe.1.1 link,
    base.release.readAt link head]

/-- A live executable range lies outside the writable regions of
both interpreters and all four hash calls. -/
theorem External.text (ex : UserSpan permissions.executable a n)
    (span : Span live a n) : External a n := by
  refine ⟨⟨span, Eval.Payload.textAway ?_ ex, Eval.Payload.textAway ?_ ex,
    fun _ => Eval.Payload.textAway ?_ ex⟩, Eval.Payload.textAway ?_ ex⟩
  all_goals exact writable (by decide) (by decide)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original locking CALL and its reads supply the script, guard
and text still present after both opcode handlers. -/
theorem Writing.external
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result)
    (stack : HashComplete hash signature key ptr address array fresh call result ended) :
    ∃ old s, LockStack permissions live 0 sp low 0x6000 0xc0ffee data (data + 25) registers
      (Split.memory sig (Script.payToPubKeyHashScript hash))
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) old 2 [(ptr, signature), (address, key)] s ∧
      ∀ a n, External a n → readLE ended.mem a n = readLE s.mem a n := by
  obtain ⟨old, v, t, u, req, dest, _, copy, _, entered, request, _, _, mem, space, ready, _⟩ :=
    h.prior.prior
  obtain ⟨s, lock, _, entry, _, kept, _⟩ := copy
  obtain ⟨_, _, _, state, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, writes⟩ := state
  have effects := (digestFrame request mem ready h.prior.path h.frame).extend
    (ripemd := ripemd) (result := result) sha.effects ripe.effects
  refine ⟨old, s, lock, ?_⟩
  intro a n safe
  have frame := safe.1.2.2.1
  rw [stack.external safe,
    effects _ _ safe.2 (frame.storeField 960 784 (by decide)) (bufferAway space safe.1.1),
    writes.externalRead (Eval.Numeric.childGap lock.inputs.copy.depth safe.1.2.1)
      (stackPrefix frame (by decide))]
  exact lock.readsAfterDup entry.2.2.2.2.1 kept a n safe.1

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
