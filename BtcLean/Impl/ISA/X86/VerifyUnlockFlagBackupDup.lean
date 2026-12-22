import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupDupSaved

/-!
  # The active and saved stacks after the flagged OP_DUP

  The linked handler allocates a temporary, grows the array and
  copies the key into payload slot two. The original two items
  remain intact. Growth and both releases use the concrete pool.

  Checked claims:
  * EvalScript reaches +723 with three owned elements and one spare slot.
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

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open StackItems (withItems)
open Core.SequencePool (Earlier)
open VerifyWitness (low)
open Eval.Dup
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {signature key tail : List UInt8} {address : Word}
  {m : Memory}

/-- The checked handler path ends with both original payloads,
a fresh copy of the key and the unchanged saved stack. -/
structure Duplicated (flags : Script.Flags) (signature key tail : List UInt8)
    (ptr address : Word) (s t u : State) : Prop where
  /-- The actual handler executes both copies, growth and both releases. -/
  calls : HandlerCalls permissions (withItems reserved [(ptr, signature), (address, key)])
    respond 0 move sp low 0x6000 (s.regs 7) (Core.SequencePool.headers 2) address
    (Core.SequencePool.headers 4) (Core.SequencePool.payload 2) key.length t u 2
  /-- All protected reads outside the scratch, temporary and main header survive. -/
  effects : Effects (withItems reserved [(ptr, signature), (address, key)])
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
  main : MainStack permissions reserved u.mem sp (Core.SequencePool.headers 4) 4
    [(ptr, signature), (address, key), (Core.SequencePool.payload 2, key)]
  /-- All three active payloads are earlier than the next allocation. -/
  earlier : Earlier live
    [(ptr, signature), (address, key), (Core.SequencePool.payload 2, key)]
  /-- The selector, saved header and saved stack agree with the original caller. -/
  saved : SavedCopy flags signature key u.mem
  /-- The handler preserves the exact unread suffix. -/
  view : ScriptRange u.mem (data + 1) (data + word (118 :: tail).length) tail
  /-- The third allocation advances the counter while preserving the import. -/
  supply : Supply u.mem 3

/-- With the original occupied slots and the actual reached
caller, OP_DUP copies the key and leaves the saved pair untouched. -/
theorem Dispatched.duplicate (run : Dispatched flags signature key tail ptr address s t)
    (lock : Lock flags signature key (118 :: tail) ptr address m s)
    (prior : Earlier live [(ptr, signature), (address, key)]) (bound : key.length ≤ 520) :
    ∃ u, Duplicated flags signature key tail ptr address s t u := by
  have env := run.source lock prior bound
  have runtime := run.runtime prior bound
  have stack := reserved.main prior rfl run.main
  have start : (⟨site 0, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t := by
    rw [site, ← run.entry.1, ← run.entry.2.1]
  have regsAt := run.entry.2.2.1
  have frame := run.entry.2.2.2.1
  have obj := lock.call.2.2.2.2.2.1
  have temp := lock.inputs.reserved.frame.field 736 24 (by decide)
  obtain ⟨array, fresh, u, via, head, stored, effects, pc, tls, regs⟩ :=
    handlerItems (f := t.flags) env (by simp) regsAt.1 regsAt.2.1 frame.alt frame.last
      stack.storage.1 stack.storage.2.1 (reserved.low lock.inputs.copy.frame) (reserved.low temp)
      (reserved.low lock.inputs.copy.output.1) (by rw [start, obj]; exact runtime)
  rw [start] at via
  obtain ⟨rfl, rfl, supply⟩ := afterDup run.supply bound via
  obtain ⟨done, pos⟩ := env.done run.entry run.fields effects pc tls regs
  have inputs : Eval.InputSlots u.mem sp data (s.regs 1) s.regs := by
    simp (disch := decide) only [Eval.InputSlots, env.slot effects]
    exact run.slots
  rw [obj] at head
  refine ⟨u, via, effects, done, pos, inputs, inputs.2.2.2.trans lock.flagsWord,
    ⟨by simp, by simp, head, stored⟩, prior.append (by simp) bound,
    run.saved.afterDup (obj ▸ effects), run.view.after ?_, supply⟩
  have fits : 1 + tail.length ≤ (118 :: tail).length := by simp [Nat.add_comm]
  obtain ⟨span, scratch, separate⟩ := lock.inputs.script
  intro i hi
  exact effects.byte (StackItems.prior _ (reserved.low (span.field 1 _ fits)))
    ((scratch.storeField 16 120 (by decide)).field 1 _ fits)
    ((lock.program.script.1.storeField 736 24 (by decide)).field 1 _ fits)
    (separate.field 1 _ fits) hi

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
