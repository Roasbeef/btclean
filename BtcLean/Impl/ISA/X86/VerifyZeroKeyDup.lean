import BtcLean.Impl.ISA.X86.VerifyZeroKeyDupSaved

/-!
  # The checked x86-64 OP_DUP with an empty key

  The linked handler grows the full array and writes a null header
  for the copy. The original two items remain intact. The null copy
  needs no payload.

  Checked claims:
  * EvalScript reaches +723 with the signature, two null keys and one
    spare slot.
  * The 32-bit flag spill and the saved verifier state still agree.
  * The third item is a separately allocated copy of the original key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open Eval.Payload.Initial (zeroKeyItems)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (withItems)
open Core.SequencePool (Earlier)
open VerifyWitness (low)
open Eval.Dup
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {signature tail : List UInt8} {address : Word}
  {m : Memory}

/-- The checked handler path ends with both original slots, a null copy of
the key and the unchanged saved stack. -/
structure ZeroKeyDuplicated (flags : Script.Flags) (signature tail : List UInt8)
    (s t u : State) : Prop where
  /-- The actual handler executes both copies, growth and both releases. -/
  calls : EmptyInserted permissions (withItems reserved (zeroKeyItems signature))
    reserveCopy 0 sp low 0x6000 (s.regs 7) (Core.SequencePool.headers 2)
    (Core.SequencePool.headers 4) 2 t u
  /-- All protected reads outside the scratch, temporary and main header survive. -/
  effects : Effects (withItems reserved (zeroKeyItems signature))
    low sp (s.regs 7) t.mem u.mem
  /-- The interpreter reaches the position increment with one charged operation. -/
  done : Done permissions (0 + coreAMD64EvalScriptBase) sp 0x6000 (registers 9)
    (0 + coreAMD64VerifyScriptBase + 523) (data + 1) (data + word (118 :: tail).length) s.regs u
  /-- The position is unchanged until the increment instruction. -/
  pos : readLE u.mem (sp + 108#64) 4 = readLE t.mem (sp + 108#64) 4
  /-- The original locking arguments have survived all external replies. -/
  inputs : Eval.InputSlots u.mem sp data (s.regs 1) s.regs
  /-- The interpreter spill still names the entire caller flag word. -/
  flagsWord : (readLE u.mem (sp + 104#64) 4).truncate 32 = Spend.coreFlagWord flags
  /-- The three items and all four slots are separate from the saved interval. -/
  main : ItemStack permissions reserved u.mem sp (Core.SequencePool.headers 4) 4
    (zeroKeyItems signature ++ [(0, [])])
  /-- All three active payloads are earlier than the next allocation. -/
  earlier : Earlier live
    (zeroKeyItems signature ++ [(0, [])])
  /-- The selector, saved header and saved stack agree with the original caller. -/
  saved : ZeroKeySaved flags signature u.mem
  /-- The handler preserves the exact unread suffix. -/
  view : ScriptRange u.mem (data + 1) (data + word (118 :: tail).length) tail
  /-- The third allocation advances the counter while preserving the import. -/
  supply : Supply u.mem 3

/-- With the original occupied slots and the actual reached
caller, OP_DUP copies the key and leaves the saved pair untouched. -/
theorem ZeroKeyDispatched.duplicate (run : ZeroKeyDispatched flags signature tail s t)
    (lock : ZeroKeyLock flags signature (118 :: tail) m s)
    (prior : Earlier live (zeroKeyItems signature)) :
    ∃ u, ZeroKeyDuplicated flags signature tail s t u := by
  have env := run.source lock prior
  have stack := reserved.withNull prior rfl run.main
  have start : (⟨site 0, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t := by
    rw [site, ← run.entry.1, ← run.entry.2.1]
  have regsAt := run.entry.2.2.1
  have frame := run.entry.2.2.2.1
  have obj := lock.call.2.2.2.2.2.1
  have temp := lock.inputs.reserved.frame.field 736 24 (by decide)
  obtain ⟨array, u, via, slots, placed, effects, pc, tls, regs⟩ :=
    handlerEmpty (f := t.flags) env (by decide) regsAt.1 regsAt.2.1 frame.alt frame.last
      (emptyGrowth prior rfl _)
  have head := placed.1
  have stored := Placed.appendEmpty (items := zeroKeyItems signature) placed
    stack.storage.1 stack.storage.2.1 (reserved.low lock.inputs.copy.frame) (reserved.low temp)
    (reserved.low lock.inputs.copy.output.1) slots effects
  rw [start] at via
  obtain ⟨rfl, supply⟩ := afterEmptyDup run.supply via
  obtain ⟨done, pos⟩ := env.done run.entry run.fields effects pc tls regs
  have inputs : Eval.InputSlots u.mem sp data (s.regs 1) s.regs := by
    simp (disch := decide) only [Eval.InputSlots, env.slot effects]
    exact run.slots
  rw [obj] at head
  refine ⟨u, via, effects, done, pos, inputs, inputs.2.2.2.trans lock.flagsWord,
    ⟨by simp, by simp, head, stored⟩, prior.appendEmpty,
    run.saved.afterDup (obj ▸ effects), run.view.after ?_, supply⟩
  have fits : 1 + tail.length ≤ (118 :: tail).length := by simp [Nat.add_comm]
  obtain ⟨span, scratch, separate⟩ := lock.inputs.script
  intro i hi
  exact effects.byte (StackItems.prior _ (reserved.low (span.field 1 _ fits)))
    ((scratch.storeField 16 120 (by decide)).field 1 _ fits)
    ((lock.program.script.1.storeField 736 24 (by decide)).field 1 _ fits)
    (separate.field 1 _ fits) hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
