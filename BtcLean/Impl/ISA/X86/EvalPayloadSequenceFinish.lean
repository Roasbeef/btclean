import BtcLean.Impl.ISA.X86.EvalPayloadSequenceDeleteFrame

/-!
  # The x86-64 interpreter return after the last push

  The final successful depth test reaches the position increment
  with the cursor at the end of the script. The linked interpreter
  releases its reader, checks the canary and returns the owned stack.

  Checked claims:
  * The reader delete uses its exact capacity, even after a shorter push.
  * The RET restores the caller with a true interpreter result.
  * The chronological stack, protected caller reads and live images survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State}

/-- With the cursor at the end of a balanced script, the actual
position increment reaches reader destruction at capacity. The
checked return leaves every stack allocation intact. -/
theorem finish (env : Inputs p live m r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript m)
    (exit : ExitFrame p heap base sp fs ret err r)
    (frame : Frame p live r m low sp fs err ret stop t.mem)
    (stored : Stack p live t.mem array count items buf cap)
    (head : Output.Header t.mem (r 7) array (array + word (24 * items.length))
      (array + word (24 * count)))
    (reader : Output.Header t.mem (sp + 288#64) buf last (buf + word cap))
    (pc : t.pc = base + 723) (tls : t.fsBase = fs)
    (regs : Live sp (r 6) t.regs)
    (cursor : readLE t.mem (sp + 184#64) 8 = stop)
    (cleanup : Releases p (protect live low array count items) response base sp buf cap t) :
    ∃ back, ViaDelete p (protect live low array count items) response base sp buf cap t back ∧
      Returns p back (Success p live r sp low fs err ret array count items m) := by
  have mapped := frame.mapped image exit.exec env.reserved.image
  have del := frame.mapped env.release.2.1 env.release.2.2 env.release.1
  have limit := reader.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at limit
  have call : (⟨base + 723, t.regs, t.flags, t.mem, fs⟩ : State) = t := by rw [← pc, ← tls]
  rw [← call] at cleanup
  obtain ⟨back, via, before, after, path, dec, step, caller, thread, abi, yes, stable⟩ :=
    finishAfterLimit (site := base + 723) (regs := t.regs) (f := t.flags) (out := t.mem)
      (n := cap) (buf := buf) (fun _ _ => callerSpan array count items)
      env exit mapped del frame.saved frame.slot frame.one frame.alt frame.endAlt frame.depth
      (cursor.trans frame.last.symm) ⟨_, .refl, rfl, rfl, rfl, regs.1, regs.2.1⟩
      reader.1 stored.reader.1.1 limit cleanup
  rw [call] at via
  obtain ⟨outer, effects⟩ := frame.returned env head stable
  refine ⟨back, via, before, after, path, dec, step, caller, thread, abi, yes,
    outer, stored.fits, stored.returned env stable, effects, ?_⟩
  intro a code initial ex span
  have kept := callerSpan array count items span
    (Output.narrow (textAway env.copy.write ex) (by decide))
  exact Eval.preserve (path.tail step) (via.mapped (frame.mapped initial ex span) ex kept) ex

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
