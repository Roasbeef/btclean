import BtcLean.Impl.ISA.RV64.VerifyKeyHashImage
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLoopFrame

/-!
  # State shared by the final two RV64 Core opcodes

  State the input to the reader independently of the current
  number of stack items. The reader reuses its temporary vector
  for the two non-push opcodes.

  Checked claims:
  * The four locking inputs and base version survive the commitment push.
  * The charged count stays at two through the twenty-byte push.
  * Four items and an independent reader remain at byte 23.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Core.StackItems (Items)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the next token the same interpreter owns the stack and
the reusable twenty-byte reader. Keep the stack depth separate
from the number of charged operations and the byte cursor. -/
structure Active (hash : List UInt8) (items : Items) (array : Word)
    (position count : Nat) (cursor : Word) (s : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- All static bytes agree with the entry image. -/
  image : ImageAt hash s.mem
  /-- The control fields have the specified charge. -/
  control : Controls s.mem count ctx.flags
  /-- The interpreter keeps the base version in s5. -/
  baseVersion : s.regs 21 = 0
  /-- The caller passes the same stack and script objects to each iteration. -/
  caller : ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧ ctx.caller r s.mem ∧
    Registers r (child sp) (0x10000 + 25) position s.regs
  /-- The cursor names the first byte of the unread suffix. -/
  current : readLE s.mem (child sp + 208) 8 = cursor
  /-- The reader still owns its original capacity. -/
  vector : ∃ finish, Core.Output.Header s.mem (child sp + 312)
    (reader 20) finish (reader 20 + word 20)
  /-- The array, occupied slots and reader have independent backing storage. -/
  store : Store permissions ctx.reserved s.mem (sp + 56) items array 4 (reader 20) 20

/-- The saved caller fixes the loop registers and both argument
addresses at the current script position. -/
theorem Active.regs {ctx : LoopFrame} {items : Items} {position count : Nat} {cursor : Word}
    (state : Active hash items array position count cursor s ctx) :
    ∃ r, r 10 = sp + 56 ∧ r 11 = 0x3000 ∧
      Registers r (child sp) (0x10000 + 25) position s.regs := by
  obtain ⟨r, dst, obj, _, regs⟩ := state.caller
  exact ⟨r, dst, obj, regs⟩

/-- The four ordered items at EQUALVERIFY are the two unlocking
items and the independently obtained digest and commitment. -/
def hashItems (ptr address : Word) (signature key hash : List UInt8) : Items :=
  [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key), (payload 3, hash)]

/-- The linked push reaches the depth check with two charges,
position two, and the cursor immediately before EQUALVERIFY. -/
theorem PushedCommitment.active
    (run : PushedCommitment hash signature key ptr address array fresh out z)
    (origin : FromHandler sig hash signature key ptr address array fresh out) :
    Active hash (hashItems ptr address signature key hash) array 2 2 (0x10000 + 23) z := by
  obtain ⟨u, read, placed⟩ := run.1
  obtain ⟨_, w, _, cont, _, literal⟩ := read.1
  obtain ⟨_, _, _, ctrl, _, r, dst, obj, regs, _, caller, baseVer⟩ := cont
  obtain ⟨count, _, ⟨refs, mask, depth, policy, _⟩, first, last, slots⟩ := ctrl
  have before : Controls w.mem 2 := ⟨refs, mask, count, depth, policy, first, last, slots⟩
  have keptRead := literal.2.2.2.1
  rw [regs.1.1] at keptRead
  have middle := before.read (protectSpan (kept (by decide))) keptRead
  have liveRegs := literal.registers regs
  obtain ⟨_, _, hold, flag, result⟩ := placed
  obtain ⟨_, _, _, _, _, _, _, _, _, s5, _⟩ := literal.2.2.1
  have frame := result.frame
  have vec := result.reader.1
  rw [liveRegs.1.1] at frame vec
  have middleCaller := caller.read (fun _ h => .inl (.inl h)) keptRead
  have preserved : PreservesCaller u.mem z.mem := by
    intro a fit low gap
    have span := kept fit
    have cell := result.kept
    rw [liveRegs.1.2.2.2.1, dst] at cell
    exact cell a 8 (duringSpan (retainedSpan span) (callerAway fit low gap (by decide)))
      (callerAway fit low gap (by decide))
  exact ⟨run.image origin, middle.after fun i hi _ => frame i 8 (by omega),
    (hold 21 (by decide)).trans (s5.trans baseVer),
    ⟨r, dst, obj, middleCaller.change preserved, liveRegs.held hold flag⟩,
    (frame 208 8 (by decide)).trans read.2.2.2.2.1, ⟨_, vec⟩, run.2.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
