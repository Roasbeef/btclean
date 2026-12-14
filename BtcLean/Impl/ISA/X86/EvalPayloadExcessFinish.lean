import BtcLean.Impl.ISA.X86.EvalPayloadExcessResult

/-!
  # The x86-64 return on the first excess push

  The linked depth comparison branches before the position
  increment. Error reporting and reader deletion preserve the
  payload stack for its caller, who owns all remaining releases.

  Checked claims:
  * The first excess depth reaches the stack-size branch.
  * The reader is released at capacity before EvalScript returns false.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Core.StackItems
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open GetOp (deletePC)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r : Nat → Word} {m heap out : Memory} {f : Flags}
  {base sp low fs err canary ret data stop array buf last a : Word} {items : Items}
  {k n cap count : Nat} {response : State → Option State} {s t : State} {script : Word}

namespace Excess

open Sequence

variable {cursor : Word} {bytes : List UInt8}

/-- With exactly 1,000 prior pushes, the post-insertion comparison
reaches the size error with both alternate-stack pointers null. -/
theorem limit
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (base + 684) cursor 1000 bytes t)
    (ready : SpareReady base sp fs (r 6) 1000 t)
    (mapped : Mapped base coreAMD64EvalScript t.mem)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size) :
    ∃ u, CheckedTrace p t u ∧
      Point p live r m low sp fs err ret stop array count items buf cap
        (base + 8016) cursor 1000 bytes u ∧ u.regs 13 = 0 ∧ u.regs 15 = 0 := by
  obtain ⟨u, path, pc, tls, eq, regs, cur, last⟩ := ready.excess mapped exec
  refine ⟨u, path, ⟨pc, tls, regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, cur, last⟩
  all_goals rw [eq]
  exacts [state.frame, state.storage, state.head, state.reader, state.iter, state.position,
    state.active]

/-- From the reached size-error branch the interpreter reports seven
to a supplied status, deletes the temporary buffer at its capacity
and returns false while retaining all 1,001 items and their array. -/
theorem finish (env : Inputs p live m r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript m)
    (exit : ExitFrame p heap base sp fs ret err r)
    (state : Point p live r m low sp fs err ret stop array count items buf cap
      (base + 8016) cursor 1000 bytes t)
    (depth : items.length = 1001) (cur : t.regs 13 = 0) (endAlt : t.regs 15 = 0)
    (cleanup : Releases p (protect live low array count items) response base sp buf cap t) :
    ∃ back, ViaDelete p (protect live low array count items) response base sp buf cap t back ∧
      Returns p back (Failed p live r sp low fs err ret array count items cursor m) := by
  have mapped := state.frame.mapped image exit.exec env.reserved.image
  have del := state.frame.mapped env.release.2.1 env.release.2.2 env.release.1
  obtain ⟨⟨pc, rs, g, mem, seg⟩, via, loc, thread, bp, no, stable⟩ :=
    release env exit mapped del state.site state.tls state.regs cur endAlt state.frame.slot
      state.reader.1 state.storage.reader.1.1 cleanup
  dsimp only at loc thread bp no stable
  subst pc seg
  have span := callerSpan array count items env.reserved.image
    (Output.narrow (textAway env.copy.write exit.exec) (by decide))
  have after := via.mapped mapped exit.exec span
  have code := region_mapped after 0 2048
  have ex := region_span exit.exec (show 0 + 2048 ≤ coreAMD64EvalScript.size by decide +kernel)
  rw [BitVec.add_zero, ← body_eq] at code ex
  have saved := Stable.saved stable env exit state.frame.saved
  obtain ⟨before, out, trace, dec, step, atRet, tls, restore, answer, eq⟩ :=
    retireAfter (f := g) false code exit.access exit.stack saved bp no ex
  have kept : Stable live low sp array count items err t.mem out.mem := eq.symm ▸ stable
  refine ⟨_, via, before, out, trace, dec, step,
    ⟨atRet, tls, restore, answer, depth, state.storage.fits, state.head.after ?_,
      kept.stack env state.storage, ?_, ?_, ?_, kept.reported env, kept.effects state.frame
        env.copy.depth, ?_⟩⟩
  · intro i hi
    exact kept.read env.copy.depth (env.copy.output.1.field i 8 hi)
      (env.copy.output.2.2.2.field i 8 hi) fun nz => (env.reserved.status nz).2.field i 8 hi
  · exact (kept.field env exit 184 8 (by decide)).trans state.iter
  · exact (congrArg (BitVec.truncate 32) (kept.field env exit 108 4 (by decide))).trans
      state.position
  · exact (congrArg (BitVec.truncate 32) (kept.field env exit 100 4 (by decide))).trans
      state.frame.ops
  intro a code initial ex span
  have hold := callerSpan array count items span
    (Output.narrow (textAway env.copy.write ex) (by decide))
  exact Eval.preserve (trace.tail step) (via.mapped (state.frame.mapped initial ex span) ex hold) ex

end Excess

end BtcLean.Impl.ISA.X86.Eval.Payload
