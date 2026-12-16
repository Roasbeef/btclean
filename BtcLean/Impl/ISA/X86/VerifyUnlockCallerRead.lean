import BtcLean.Impl.ISA.X86.VerifyUnlockCallerStart

/-!
  # The two save areas from HASH160 to the comparison

  Loading the literal and the next opcode touches the reader, the
  frame's mutable control words and the last free stack slot. Both
  reader calls leave the verifier saves above those writes.

  Checked claims:
  * Both save areas and their guard survive the two actual opcode
    reads, the push, and dispatch into OP_EQUALVERIFY.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The literal insertion and both reads keep the saved interpreter
and verifier registers from the call that reached HASH160. -/
theorem AtEqualVerify.caller
    (site : AtEqualVerify hash signature key ptr address array fresh call result v)
    (old : Caller result.mem) (size : hash.length = 20) :
    Caller v.mem := by
  obtain ⟨checked, next, entry, pushed, advance, target⟩ := site.1
  obtain ⟨_, _, ended, loop, ready, placed, finish, atPush, endPush⟩ := pushed
  have state := old.after finish.callerReads
  obtain ⟨_, slots, _⟩ := endPush.read.stack.storage.2.1.withReader
    endPush.read.stack.storage.2.2 (endPush.read.space size)
  have first := endPush.read.via.2.1.2.2.2.1
  obtain ⟨_, _, _, _, second, _⟩ := target.read.via
  apply state.after
  intro a n span gap frame obj _
  have lo : DisjointRead low 136 a n := gap.storeField 3968 136 (by decide)
  have pos := frame.storeField 108 4 (by decide)
  have cursor := frame.storeField 184 8 (by decide)
  have op := frame.storeField 180 4 (by decide)
  have vec := frame.storeField 288 24 (by decide)
  have through := endPush.push.kept slots (span.mono fun _ h => .inl (.inl h))
    (gap.storeField 4080 24 (by decide)) (frame.storeField 112 8 (by decide)) obj
  rw [target.mem, Eval.charge, (frame.storeField 100 4 (by decide)).read_store,
    second _ _ (span.mono fun _ h => .inl (.inl h)) (lo.storeField 16 120 (by decide))
      cursor op vec, advance.path.mem, Eval.increment, pos.read_store, endPush.mem,
    through, first _ _ (span.mono fun _ h => .inl (.inl h)) lo cursor op vec,
    atPush.path.mem, Eval.increment, pos.read_store]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
