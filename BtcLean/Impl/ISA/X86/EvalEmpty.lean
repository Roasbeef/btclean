import BtcLean.Impl.ISA.X86.EvalReturn

/-!
  # The x86-64 EvalScript return on empty base scripts

  Link both storage modes and both error paths to the same checked
  return. The interpreter executes no opcode and invokes no external
  runtime helper on the initialized path.

  Checked claims:
  * The linked interpreter returns true with a restored caller.
  * Separate output fields contain the initial code separator
    position, its initialization flag and the requested success code.
  * Only the execution data and optional error slot change outside
    the interpreter frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store32 readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base sp fs err data canary ret : Word}

private theorem callerAfter (frame : Framed m heap sp 1848)
    (h : Caller p m sp fs err data canary ret) : Caller p heap sp fs err data canary ret := by
  obtain ⟨tls, safe, out, value, arg, apart, slot, valid⟩ := h
  exact ⟨tls, safe, out, (frame _ _ safe).trans value, arg, apart,
    (frame _ _ (ret_apart sp)).trans slot, valid⟩

private theorem emptyAfter {a : Word} (frame : Framed m heap sp 1848)
    (h : Empty p m sp a) : Empty p heap sp a := by
  obtain ⟨access, safe, repr⟩ := h
  refine ⟨access, safe, ?_⟩
  rw [frame _ _ safe]
  exact repr

/-- The interpreter returns one, restores all six callee saves, pops
the return word and confines the remaining writes to its own frame. -/
def Returned (r : Nat → Word) (m : Memory) (sp fs err ret : Word) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
  Framed (result err (r 9) m) t.mem sp 1848

private theorem runBody (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (text : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (stack : r 4 = sp + 1848)
    (live : Live sp (r 6) regs) (baseVer : (r 8).truncate 32 = 0)
    (caller : Caller p m sp fs err (r 9) canary ret)
    (saved : Saved m sp err canary r)
    (empty : Empty p m sp (r 6)) (out : Outputs p sp err (r 9))
    (ex : UserSpan p.executable base body.size) :
    Returns p ⟨base + 166, regs, f, m, fs⟩ (Returned r m sp fs err ret) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, ver, data, slot⟩ := saved
  obtain ⟨_, ⟨pc, rs, fl, mem, seg⟩, start, dest, keep, fsEq, frame, zero, args⟩ :=
    version (f := f) (fs := fs) mapped access write live slot data (ver.trans baseVer) ex
  dsimp only at dest keep fsEq frame zero args
  subst pc seg
  apply Returns.prepend start
  have first := preserve start mapped ex
  have init : Framed m mem sp 1848 := fun a n gap =>
    frame a n (fun i hi => le_trans (by decide : 1784 ≤ 1848) (gap i hi))
  obtain ⟨_, ⟨pc, rs', fl', mem', seg⟩, next, dest, top, bp, fsEq, stores, ready⟩ :=
    setup (f := fl) (fs := fs) first safe access write aligned keep args
      (emptyAfter init empty) zero ex
  dsimp only at dest top bp fsEq stores ready
  subst pc seg
  apply Returns.prepend next
  have current := preserve next first ex
  have full := preserve (start.trans next) text exec
  obtain ⟨_, ⟨pc, rs'', fl'', mem'', seg⟩, loop, exit, top', bp', fsEq, cur, last, ok,
      vec, writes⟩ :=
    skip (f := fl') (fs := fs) current full exec access write top bp ready out ex
  dsimp only at exit top' bp' fsEq cur last ok vec writes
  subst pc seg
  apply Returns.prepend loop
  have final : Framed (result err (r 9) m) mem'' sp 1784 := fun a n gap =>
    (writes a n gap).trans (result_frame err (r 9) (fun a n gap =>
      (stores a n gap).trans (frame a n gap)) a n gap)
  have done : Exit base fs sp err (r 9) m ⟨base + 1344, rs'', fl'', mem'', fs⟩ :=
    ⟨rfl, top', bp', rfl, cur, last, ok, vec, final⟩
  obtain ⟨before, after, rest, tail, step, pc, same, restored, one, unchanged⟩ :=
    cleanup (preserve loop current ex) access stack caller saved out done ex
  refine ⟨before, after, rest, tail, step, pc, same, restored, one, ?_⟩
  rw [unchanged]
  exact fun a n gap => final a n (fun i hi => le_trans (by decide : 1784 ≤ 1848) (gap i hi))

/-- With initialized guard bytes and a base version, the linked
interpreter returns success for either empty storage representation
and either error pointer choice. Every step checks access permissions. -/
theorem returns_empty (ready : Warm p m base sp)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (stack : r 4 = sp + 1848)
    (baseVer : (r 8).truncate 32 = 0)
    (arg : UserSpan p.readable (sp + 1856#64) 8)
    (slot : readLE m (sp + 1856#64) 8 = err)
    (caller : Caller p m sp fs err (r 9) canary ret)
    (empty : Empty p m sp (r 6)) (out : Outputs p sp err (r 9)) :
    Returns p ⟨base, r, f, m, fs⟩ (Returned r m sp fs err ret) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have image := region_mapped ready.text 0 2048
  have fetch := region_span ready.exec fits
  have safe := region_apart ready.safe fits
  rw [BitVec.add_zero, ← body_eq] at image fetch safe
  have ⟨tls, apart, _, value, _⟩ := caller
  obtain ⟨_, ⟨pc, regs, flags, heap, seg⟩, init, dest, top, bp, script, fsEq, frame, saved⟩ :=
    initialized (f := f) ready write stack arg slot tls apart value
  dsimp only at dest top bp script fsEq frame saved
  subst pc seg
  apply Returns.prepend init
  have live : Live sp (r 6) regs := ⟨top, bp, script⟩
  obtain ⟨before, after, path, tail, step, pc, same, restored, one, written⟩ :=
    runBody (f := flags) (frame.mapped safe image) safe (frame.mapped ready.safe ready.text)
      ready.exec access write aligned stack live baseVer (callerAfter frame caller) saved
      (emptyAfter frame empty) out fetch
  exact ⟨before, after, path, tail, step, pc, same, restored, one,
    fun a n gap => (written a n gap).trans (result_frame err (r 9) frame a n gap)⟩

/-- The error output when present occupies a separate field from both
writes to the interpreter's execution data. -/
def Separate (err data : Word) : Prop :=
  err ≠ 0 → DisjointRead err 4 (data + 36) 4 ∧ DisjointRead err 4 (data + 33) 1

private theorem initializedByte (m : Memory) (a : Word) :
    readLE (storeLE 1 m a 1) a 1 = 1 := by
  rw [readByte]
  simp [storeLE]

/-- The output fields contain the initial code separator position,
its initialization bit and the zero success code if requested. -/
theorem result_fields (m : Memory) (sep : Separate err data) :
    (readLE (result err data m) (data + 36) 4).truncate 32 = -1 ∧
    readLE (result err data m) (data + 33) 1 = 1 ∧
    (err ≠ 0 → (readLE (result err data m) err 4).truncate 32 = 0) := by
  by_cases absent : err = 0
  · simp only [result, pending, ite_eq_left absent]
    rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), readLE_store32, initializedByte]
    exact ⟨rfl, rfl, fun h => (h absent).elim⟩
  · simp only [result, pending, ite_eq_right absent]
    obtain ⟨pos, init⟩ := sep absent
    rw [pos.read_store, init.read_store, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      readLE_store32, initializedByte]
    exact ⟨rfl, rfl, fun _ => readLE_store32 ..⟩

/-- With separate outputs, the caller sees an initialized code separator
position of minus one and a zero error code if requested. -/
theorem Returned.fields {t : State} (h : Returned r m sp fs err ret t)
    (out : Outputs p sp err (r 9)) (sep : Separate err (r 9)) :
    (readLE t.mem (r 9 + 36) 4).truncate 32 = -1 ∧
    readLE t.mem (r 9 + 33) 1 = 1 ∧
    (err ≠ 0 → (readLE t.mem err 4).truncate 32 = 0) := by
  have frame := h.2.2.2.2
  obtain ⟨pos, init, status⟩ := result_fields m sep
  rw [frame _ _ out.1.2.flip, frame _ _ out.2.1.2.flip]
  refine ⟨pos, init, fun nz => ?_⟩
  rw [frame _ _ (out.2.2 nz).2.flip]
  exact status nz

end BtcLean.Impl.ISA.X86.Eval
