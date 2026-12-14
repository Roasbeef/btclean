import BtcLean.Impl.ISA.RV64.EvalPayloadFull

/-!
  # Returning from the RV64 push paths to the reader loop

  Both linked insertions reach the same depth check. When that
  check passes, the interpreter increments the opcode position
  exactly once and tests the byte cursor against the script end.

  Checked claims:
  * Either insertion retains the live unread suffix.
  * With a byte left, the checked test reaches the reader loop.
  * With no bytes left and balanced conditionals, it reaches the
    successful cleanup branch.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small)
open Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m out : Memory}
  {base old array buf ptr cursor stop : Word} {r regs : Nat → Word}
  {d count cap pos : Nat} {bytes suffix : List UInt8}

/-- The full-stack helper neither releases nor changes any live
script bytes outside its frame and the updated vector header. -/
theorem Full.Result.remaining
    (result : Full.Result live r old array buf ptr d cap bytes m out)
    (view : ScriptRange m cursor stop suffix) (span : Span live cursor suffix.length)
    (low : DisjointRead (r 2 + -112) 112 cursor suffix.length)
    (stack : DisjointRead (r 9) 24 cursor suffix.length) :
    ScriptRange out cursor stop suffix := by
  apply view.after
  intro i hi
  have fits : i + 1 ≤ suffix.length := hi
  have eq := result.kept _ _ (span.field i 1 fits)
    (low.field i 1 fits) (stack.field i 1 fits)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The in-place insertion also retains the unread script bytes. -/
theorem Spare.Result.remaining
    (result : Spare.Result live r array buf ptr d count cap bytes m out)
    (view : ScriptRange m cursor stop suffix) (span : Span live cursor suffix.length)
    (stack : DisjointRead (r 9) 24 cursor suffix.length) :
    ScriptRange out cursor stop suffix :=
  view.after fun _ hi => result.kept.byte span (stack.storeField 8 8 (by decide)) hi

/-- With the stack-size test passed and no open conditionals, the
linked cursor test advances to the next reader iteration exactly
when bytes remain. It leaves all memory unchanged in both cases. -/
theorem advancePush (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (held : Held r regs) (active : regs 24 = -1)
    (index : r 23 = word pos) (small : pos < 10000)
    (balanced : readLE m (r 2 + 96) 8 = 0)
    (view : ScriptRange m (readLE m (r 2 + 208) 8) (r 27) suffix) :
    ∃ next, CheckedTrace p ⟨base + 508, regs, m⟩
      ⟨if suffix = [] then base + 11122 else base + 372, next, m⟩ ∧
      next 23 = word (pos + 1) ∧ next 24 = -1 ∧
      ∀ j, j ∈ [2, 3, 4, 9, 18, 19, 21, 22, 27] → next j = r j := by
  obtain ⟨code, exec⟩ :=
    executableWindow image ex limitCode_eq (by decide) (by decide) (by decide +kernel)
  have top := held 2 (by decide)
  obtain ⟨⟨dest, next, heap⟩, trace, target, eq, step, done⟩ :=
    advance (r := regs) code (top.symm ▸ access) (top.symm ▸ aligned) exec
  dsimp only at target eq step done
  rw [top, held 27 (by decide), balanced, ite_eq_left rfl] at target
  have branch : dest = if suffix = [] then base + 11122 else base + 372 := by
    cases suffix with
    | nil =>
      rw [view.empty.mpr rfl, ite_eq_right (by omega), BitVec.add_assoc] at target
      exact target
    | cons op rest =>
      rw [ite_eq_left view.live, BitVec.add_assoc] at target
      exact target
  rw [branch, eq, BitVec.add_assoc] at trace
  rw [held 23 (by decide), index, show word pos + 1 = word (pos + 1) from
    (BitVec.ofNat_add pos 1).symm, extend_small (by omega)] at step
  refine ⟨next, trace, step, (done _ (by decide) (by decide)).trans active, ?_⟩
  intro j hj
  refine (done j ?_ ?_).trans (held j ?_)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega

end BtcLean.Impl.ISA.RV64.Eval.Payload
