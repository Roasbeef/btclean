import BtcLean.Impl.ISA.RV64.EvalConstants
import BtcLean.Impl.ISA.RV64.EvalCopyCall
import BtcLean.Impl.ISA.RV64.EvalPositiveReturn

/-!
  # The RV64 copy helper inputs for OP_0

  The reader and the copy helper reuse the same 112 bytes below the
  interpreter frame. The copy needs the original size constants, stack
  header and guard, together with the reader's empty output.

  Checked claims:
  * The active first iteration reaches the copy helper with the cursor
    after the first OP_0, whether or not more bytes remain.
  * The checked prefix preserves both size constants and the empty
    main stack. The source vector comes from the token read.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open Numeric (LiveExit SeparateData ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap saved : Memory} {r regs : Nat → Word}
  {sp base guard canary data stop : Word}

/-- These five registers determine the copy helper's entry requirements. -/
def arguments (base sp stack : Word) : Nat → Word
  | 1 => base + 1376
  | 2 => sp
  | 10 => stack
  | 11 => 0
  | 12 => sp + 312
  | _ => 0

/-- The linked helper and its constant data at interpreter entry. -/
structure Inputs (p : Permissions) (live : Word → Prop) (m : Memory)
    (r : Nat → Word) (base sp guard canary : Word) : Prop where
  /-- The stack header and interpreter frame are distinct live objects. -/
  reserved : LiveExit live base sp (r 10) (r 16)
  /-- The copy helper reuses the token reader's stack space. -/
  copy : StackCopy.Inputs p live m (arguments base sp (r 10))
    (base + -0x4b752) (sp + -112) guard canary
  /-- The original main stack has no backing storage. -/
  empty : Output.Header m (r 10) 0 0 0
  /-- Initialization leaves the main stack alone. -/
  separate : Eval.Outside r (r 10) 24
  /-- The reciprocal lies outside the interpreter and output writes. -/
  inv : SeparateData r sp (base + -0x4b752 + 0x2f6bca#64) coreRV64InverseThree.size
  /-- The maximum element count lies outside the same writes. -/
  maximum : SeparateData r sp (base + -0x4b752 + 0x2f9a5a#64) coreRV64VectorMax.size
  /-- The allocator preserves the guard pointer. -/
  cell : Span live (base + 0x6bba48#64) 8
  /-- The allocator preserves the reciprocal for the later stack limit check. -/
  factor : Span live (base + 0x2ab478#64) coreRV64InverseThree.size

/-- The helper sees the actual caller registers and the newly empty
source vector. The cursor identifies the next unread byte. -/
def ReadyAt (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp guard canary cursor : Word) (t : State) : Prop :=
  t.pc = base + -0x4b752 ∧ t.regs 1 = base + 1376 ∧ t.regs 2 = sp ∧ t.regs 3 = r 3 ∧
    t.regs 4 = r 4 ∧ t.regs 9 = r 10 ∧ t.regs 10 = r 10 ∧ t.regs 19 = r 16 ∧
    readLE t.mem (sp + 208) 8 = cursor ∧ readLE t.mem (sp + 96) 8 = 0 ∧
    readLE t.mem (t.regs 12 + 8) 8 = readLE t.mem (t.regs 12) 8 ∧
    Output.Header t.mem (r 10) 0 0 0 ∧
    StackCopy.Inputs p live t.mem t.regs (base + -0x4b752) (sp + -112) guard canary ∧
    AfterRead r m t.mem sp ∧ ∃ saved, ExitFrame p saved t.mem base sp guard canary r

/-- For a single OP_0, the reader has reached the end of the script. -/
def Ready (p : Permissions) (live : Word → Prop) (m : Memory) (r : Nat → Word)
    (base sp guard canary : Word) (t : State) : Prop :=
  ReadyAt p live m r base sp guard canary (t.regs 27) t

private theorem setup (h : Inputs p live m r base sp guard canary)
    (run : CheckedTrace p ⟨base, r, m⟩ ⟨base + -0x4b752, regs, heap⟩)
    (frame : AfterRead r m heap sp) (exit : ExitFrame p saved heap base sp guard canary r)
    (top : regs 2 = sp) (link : regs 1 = base + 1376) (dst : regs 10 = r 10)
    (point : regs 11 = 0) (src : regs 12 = sp + 312) :
    StackCopy.Inputs p live heap regs (base + -0x4b752) (sp + -112) guard canary := by
  have b := h.copy
  obtain ⟨_, ptr, _, _, _, value, _⟩ := exit.check
  refine ⟨⟨b.code.span, b.code.apart, run.mapped b.code.mapped b.exec.2⟩,
    ⟨b.alloc.span, b.alloc.apart, run.mapped b.alloc.mapped b.entry.2⟩,
    b.exec, b.entry, top.trans b.stack, b.aligned, ?_, b.frame, b.read, b.write,
    ⟨b.cell.1, ?_, b.cell.2.2⟩,
    ⟨Numeric.mappedAfterRead frame b.inv.2.2 h.inv b.inv.1, b.inv.2⟩,
    ⟨Numeric.mappedAfterRead frame b.maximum.2.2 h.maximum b.maximum.1, b.maximum.2⟩,
    ?_, point, ?_, ?_⟩
  · rw [link]
    exact b.link
  · simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    exact ptr
  · rw [dst]
    exact b.stackVec
  · rw [src, dst]
    exact b.source
  · rw [dst]
    exact ⟨b.key.1, b.key.2.1, value, b.key.2.2.2⟩

/-- The first OP_0 advances the cursor one byte and invokes the linked
copy helper with the original stop pointer, position and count. -/
theorem readyAt {tail : List UInt8}
    (prog : Program p m base sp guard canary r data stop (0 :: tail))
    (env : Inputs p live m r base sp guard canary) (off : r 12 &&& 64 = 0)
    (small : (0 :: tail).length ≤ 10000) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      ReadyAt p live m r base sp guard canary (data + 1) t ∧
      t.regs 18 = r 11 ∧ t.regs 22 = 0 ∧ t.regs 23 = 0 ∧ t.regs 27 = stop ∧
      References t.mem sp ∧ readLE t.mem (sp + 72) 8 = 0 ∧
      readLE t.mem (sp + 112) 8 = r 12 &&& 64 ∧ Output.Header t.mem (sp + 312) 0 0 0 ∧
      Constants r sp data t.mem) := by
  obtain ⟨⟨pc, rs, mem⟩, run, ⟨site, ⟨top, gp, tp, stack, obj, err⟩, ok, ver, index, active,
      last, refs, depth, count, minimal, cursor, op, vec⟩, frame, ⟨mask, _, slots⟩, saved,
      exit⟩ := firstTokenWithMask prog small (.inl rfl) true
  dsimp only at site top gp tp stack obj err ok ver index active last refs depth count minimal
  dsimp only at cursor op vec frame exit
  subst pc
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at mapped fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have empty : Output.Header mem (r 10) 0 0 0 := env.empty.after
    (fun i => Numeric.fieldAfterRead frame env.copy.stackVec.2.2.2.2
      ⟨env.reserved.away.flip, env.separate⟩ i 8)
  have tail : readLE mem (sp + 320) 8 = 0 := by
    have h := vec.2.1
    rw [BitVec.add_assoc] at h
    exact h
  have size : (readLE mem (rs 2 + 320) 8 - readLE mem (rs 2 + 312) 8).toNat ≤ 520 := by
    rw [top, tail, vec.1]
    decide
  obtain ⟨⟨pc, mid, heap⟩, route, dest, _, _, same, keep⟩ :=
    afterRead (n := 0) mapped (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      ok ver active size (by rw [top]; exact op) (by decide) ex
  dsimp only at dest same keep
  rw [ite_eq_right (by decide)] at dest
  subst pc heap
  have cur := (keep 2 (by decide)).trans top
  have stk := (keep 9 (by decide)).trans stack
  obtain ⟨⟨pc, rs', out⟩, invoke, dest, link, dst, pos, src, same, held⟩ :=
    callCopy (r := mid) mapped (cur.symm ▸ exit.access) (cur.symm ▸ exit.aligned)
      (by rw [stk]; exact env.copy.stackVec.2.1) (by rw [stk]; exact env.copy.stackVec.2.2.2.1)
      (stk.symm ▸ empty) (cur.symm ▸ refs) (cur.symm ▸ minimal.trans off) ex
  dsimp only at dest link dst pos src same held
  subst pc out
  have all := (run.trans route).trans invoke
  have arg := dst.trans stk
  have start := (held 2 (by decide)).trans cur
  have atEnd := (held 27 (by decide)).trans ((keep 27 (by decide)).trans last)
  rw [cur] at src
  refine ⟨_, all, ⟨rfl, link, start, ?_, ?_, (held _ (by decide)).trans stk, arg, ?_,
    cursor, depth, ?_, empty, setup env all frame exit start link arg pos src,
    frame, saved, exit⟩, ?_, ?_, ?_, atEnd, refs, count, minimal, vec, ⟨mask, slots⟩⟩
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans gp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans tp)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans err)
  · dsimp only
    rw [src, vec.1, vec.2.1]
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans obj)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans ver)
  · exact (held _ (by decide)).trans ((keep _ (by decide)).trans index)

/-- With minimal-push policy off, the linked interpreter reads OP_0
and calls the copy helper on the initially empty stack. -/
theorem ready (prog : Program p m base sp guard canary r data stop [0])
    (env : Inputs p live m r base sp guard canary) (off : r 12 &&& 64 = 0) :
    CheckedArrives p ⟨base, r, m⟩ (Ready p live m r base sp guard canary) := by
  obtain ⟨t, run, state, _, _, _, last, _⟩ := readyAt prog env off (by simp)
  have endPtr : data + 1 = stop := by
    have distance := prog.view.distance
    change stop - data = 1 at distance
    rw [← distance, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [endPtr, ← last] at state
  exact ⟨t, run, state⟩

end BtcLean.Impl.ISA.RV64.Eval.Copy
