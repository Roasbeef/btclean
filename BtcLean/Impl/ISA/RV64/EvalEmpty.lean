import BtcLean.Impl.ISA.RV64.EvalReturn

/-!
  # RV64 EvalScript on an empty base-version script

  EvalScript succeeds on an empty program. VerifyScript must still
  inspect the final stack to decide the input. Both storage modes and
  both error pointer paths share the same cleanup and ABI guarantees.

  Checked claims:
  * Execution from the linked entry reaches a decoded return with
    success, preserved caller registers and the specified writes.
  * The only writes outside the interpreter frame initialize execution
    data and report success when the caller supplies an error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m heap : Memory}
  {base sp guard canary : Word}

private theorem emptyAfter {a : Word} (frame : Framed m heap sp 1744)
    (e : Empty p m sp a) : Empty p heap sp a := by
  obtain ⟨access, safe, repr⟩ := e
  refine ⟨access, safe, ?_⟩
  rw [frame _ _ safe]
  exact repr

private theorem canaryAfter (frame : Framed m heap sp 1744)
    (h : Canary p m base sp guard canary r) : Canary p heap base sp guard canary r := by
  obtain ⟨cell, ptr, safe, apart, valid, value, outside, sep⟩ := h
  exact ⟨cell, (frame _ _ safe).trans ptr, safe, apart, valid,
    (frame _ _ outside).trans value, outside, sep⟩

/-- The interpreter returns true. The caller sees only the execution
data updates and optional error write outside the stack frame. -/
def Returned (r : Nat → Word) (m : Memory) (sp : Word) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
  Framed (result r m) t.mem sp 1744

private theorem runBody (mapped : Text.Mapped base body m)
    (safe : DisjointRead sp 1744 base body.size)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 1744)
    (link : r 1 &&& ~~~1 = r 1)
    (live : Live r sp regs) (version : (r 14).truncate 32 = 0)
    (check : Canary p m base sp guard canary r)
    (saved : Saved m sp canary r)
    (empty : Empty p m sp (r 11)) (out : Outputs p sp r)
    (ex : TextAccess p base body.size) :
    Returns p ⟨base + 236, regs, m⟩ (Returned r m sp) := by
  obtain ⟨⟨pc, rs, mem⟩, start, dest, kept, ver, one, len, frame, init⟩ :=
    setup mapped safe access write aligned live version saved empty ex
  dsimp only at dest kept ver one len frame init
  subst pc
  apply Returns.prepend start
  have first := start.mapped mapped ex.2
  obtain ⟨⟨addr, rs', mem'⟩, loop, atExit, top, gp, tp, ok, cur, last, vec, writes⟩ :=
    skip first access write aligned kept ver one len init out ex
  dsimp only at atExit top gp tp ok cur last vec writes
  subst addr
  apply Returns.prepend loop
  have now := loop.mapped first ex.2
  have final : Framed (result r m) mem' sp 1624 := fun a n sep =>
    (writes a n sep).trans (result_frame r frame a n sep)
  have done : Exit base sp r m ⟨base + 538, rs', mem'⟩ :=
    ⟨rfl, top, gp, tp, ok, cur, last, vec, final⟩
  obtain ⟨before, after, rest, ret, step, pc, restored, success, same⟩ :=
    cleanup now access aligned stack link check saved out done ex
  refine ⟨before, after, rest, ret, step, pc, restored, success, ?_⟩
  rw [same]
  exact fun a n sep => final a n (fun i hi => le_trans (by decide : 1624 ≤ 1744) (sep i hi))

/-- The linked RV64 interpreter returns success on an empty base-version
program with initialized statics. Both inline and external storage and
both error pointer choices are covered. -/
theorem returns_empty (ready : Warm p m base sp)
    (access : Span p.readable sp 1744) (write : Span p.writable sp 1744)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp + 1744)
    (link : r 1 &&& ~~~1 = r 1) (version : (r 14).truncate 32 = 0)
    (check : Canary p m base sp guard canary r)
    (empty : Empty p m sp (r 11)) (out : Outputs p sp r) :
    Returns p ⟨base, r, m⟩ (Returned r m sp) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped ready.text 0 1408
  have fetch := region_span ready.exec.2 fits
  have safe := region_apart ready.safe fits
  rw [BitVec.add_zero] at image fetch safe
  have ex : TextAccess p base body.size := ⟨ready.exec.1, fetch⟩
  have ⟨cell, ptr, cellSafe, _, valid, value, guardSafe, _⟩ := check
  obtain ⟨⟨pc, regs, heap⟩, init, dest, live, frame, saved⟩ :=
    initialized ready write aligned stack cell ptr cellSafe valid value guardSafe
  dsimp only at dest live frame saved
  subst pc
  apply Returns.prepend init
  obtain ⟨before, after, path, ret, step, addr, restored, success, written⟩ :=
    runBody (frame.mapped safe image) safe access write aligned stack link live version
      (canaryAfter frame check) saved (emptyAfter frame empty) out ex
  exact ⟨before, after, path, ret, step, addr, restored, success,
    fun a n sep => (written a n sep).trans (result_frame r frame a n sep)⟩

/-- A caller that provides separate error and execution data fields
sees the initialized position, its flag and the requested success code. -/
theorem Returned.fields {t : State} (h : Returned r m sp t)
    (out : Outputs p sp r) (sep : Separate r) :
    (readLE t.mem (r 15 + 36) 4).truncate 32 = -1 ∧
    readLE t.mem (r 15 + 33) 1 = 1 ∧
    (r 16 ≠ 0 → (readLE t.mem (r 16) 4).truncate 32 = 0) := by
  have frame := h.2.2.2
  obtain ⟨pos, init, err⟩ := result_fields m sep
  rw [frame _ _ out.1.2.flip, frame _ _ out.2.1.2.flip]
  refine ⟨pos, init, fun nz => ?_⟩
  rw [frame _ _ (out.2.2 nz).2.flip]
  exact err nz

end BtcLean.Impl.ISA.RV64.Eval
