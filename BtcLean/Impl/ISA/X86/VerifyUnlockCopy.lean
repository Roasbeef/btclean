import BtcLean.Impl.ISA.X86.VerifyUnlockSource
import BtcLean.Impl.ISA.X86.EvalDupDone

/-!
  # The two inherited items after the linked x86-64 OP_DUP

  The locking script supplies its next instruction from the original
  byte range. Growth relocates the two inherited headers, then a third
  header refers to the independently copied key. One spare slot remains.

  Checked claims:
  * The duplicated stack still has the original CHECKSIG inputs.
  * After the checked call path from handler entry to +723 the
    three live items are the signature, key and a fresh key copy.
  * The remaining script bytes and interpreter frame are preserved.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary move fresh ptr buf data stop array address : Word}
  {live : Word → Prop} {response : State → Option State} {s t u v : State}
  {src endSig : Word} {program tail signature key : List UInt8}
  {items : StackItems.Items} {count : Nat}

open Eval.Dup StackItems

/-- The actual locking call and decode precede OP_DUP. After its calls,
the position increment at +723 sees three items and the same suffix. -/
def CopiedKey (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias move sp low fs canary data stop : Word) (r : Nat → Word) (m : Memory)
    (tail signature key : List UInt8) (old ptr address array fresh : Word) (v t : State) : Prop :=
  let items := [(ptr, signature), (address, key)]
  ∃ s,
    LockStack p live bias sp low fs canary data stop r m (118 :: tail) old 2 items s ∧
    CheckedTrace p s v ∧
    AtCursor p s.mem s.regs (bias + coreAMD64EvalScriptBase) sp fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) (data + 1) stop v ∧
    HandlerCalls p (withItems live items) response bias move sp low fs (s.regs 7)
      old address array fresh key.length v t 2 ∧
    Effects (withItems live items) low sp (s.regs 7) v.mem t.mem ∧
    Done p (bias + coreAMD64EvalScriptBase) sp fs (r 9)
      (bias + coreAMD64VerifyScriptBase + 523) (data + 1) stop s.regs t ∧
    (readLE t.mem (sp + 108#64) 4 = readLE v.mem (sp + 108#64) 4 ∧
      Eval.InputSlots t.mem sp data (s.regs 1) s.regs) ∧
    MainStack p live t.mem sp array 4 (items ++ [(fresh, key)]) ∧
    ScriptRange t.mem (data + 1) stop tail

/-- The reached scriptSig history forces the full branch and supplies
both earlier items. With the actual handler responses OP_DUP preserves
the unread tail and duplicates the key in disjoint storage. -/
theorem DupPrefix.copyKey {old : Word}
    (path : DupPrefix p live response bias move sp low fs canary src endSig data stop r f m
      program tail old count [(ptr, signature), (address, key)] v)
    (bound : key.length ≤ 520)
    (runtime : HandlerRuntime p (withItems live [(ptr, signature), (address, key)])
      response bias move sp low fs (sp + 1984#64) old address key.length v 2) :
    ∃ array fresh t, CopiedKey p live response bias move sp low fs canary data stop r m
      tail signature key old ptr address array fresh v t := by
  have full := path.capacity rfl
  subst count
  obtain ⟨_, s, _, _, lock, run, entry, ⟨fields, inputs⟩, stack, view⟩ := path
  have env := lock.twoSource run entry stack bound
  have start : (⟨site bias, v.regs, v.flags, v.mem, fs⟩ : State) = v := by
    rw [site, ← entry.1, ← entry.2.1]
  have regsAt := entry.2.2.1
  have frame := entry.2.2.2.1
  have obj := lock.call.2.2.2.2.2.1
  have temporary := lock.inputs.reserved.frame.field 736 24 (by decide)
  obtain ⟨array, fresh, t, via, head, stored, effects, pc, tls, regs⟩ :=
    handlerItems (f := v.flags) env (by simp) regsAt.1 regsAt.2.1 frame.alt frame.last
      stack.storage.1 stack.storage.2.1 lock.inputs.copy.frame temporary
      lock.inputs.copy.output.1 (by rw [start, obj]; exact runtime)
  rw [start] at via
  obtain ⟨done, pos⟩ := env.done entry fields effects pc tls regs
  have recovered : Eval.InputSlots t.mem sp data (s.regs 1) s.regs := by
    simp (disch := decide) only [Eval.InputSlots, env.slot effects]
    exact inputs
  rw [obj] at head
  refine ⟨array, fresh, t, s, lock, run, entry, via, effects, done, ⟨pos, recovered⟩,
    ⟨by simp, by simp, head, stored⟩, view.after ?_⟩
  have fits : 1 + tail.length ≤ (118 :: tail).length := by simp [Nat.add_comm]
  obtain ⟨span, scratch, separate⟩ := lock.inputs.script
  intro i hi
  exact effects.byte ((span.field 1 _ fits).mono fun _ h => .inl h)
    ((scratch.storeField 16 120 (by decide)).field 1 _ fits)
    ((lock.program.script.1.storeField 736 24 (by decide)).field 1 _ fits)
    (separate.field 1 _ fits) hi

end BtcLean.Impl.ISA.X86.Verify
