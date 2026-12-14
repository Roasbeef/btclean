import BtcLean.Impl.ISA.X86.EvalLimit

/-!
  # Last x86-64 interpreter iteration and return

  The counter update is internal to the interpreter. A supplied error
  pointer also receives SCRIPT_ERR_OK. Neither change touches the live
  caller data, the return address or the thread canary.

  Checked claims:
  * An allocated data vector reaches cleanup with its original pointer.
  * A balanced last iteration within the combined stack limit reaches
    the checked return, with or without an error pointer.
  * The caller receives true, recovers its registers and retains every
    byte outside the two specified writes.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs ret err arg a : Word} {n : Nat}

/-- All fields read after the last successful push, including the
optional error pointer and the interpreter's saved registers. -/
structure ExitFrame (p : Permissions) (m : Memory) (base sp fs ret err : Word)
    (r : Nat → Word) : Prop where
  /-- The full linked interpreter is present. -/
  image : Mapped base coreAMD64EvalScript m
  /-- All bytes of the interpreter are executable. -/
  exec : UserSpan p.executable base coreAMD64EvalScript.size
  /-- The interpreter frame can be read. -/
  access : UserSpan p.readable sp 1848
  /-- The opcode counter lies in the writable frame. -/
  write : UserSpan p.writable sp 1848
  /-- RSP initially points to the caller's return address. -/
  stack : r 4 = sp + 1848
  /-- The register saves, return word and canary survived the opcode. -/
  kept : Retained p m sp fs ret r
  /-- The thread canary is outside the private frame. -/
  safe : DisjointRead sp 1848 (fs + 40) 8
  /-- A supplied error field is writable and separate from the frame. -/
  out : err ≠ 0 → Output p sp err 4
  /-- Reporting success preserves the canary and return word. -/
  apart : err ≠ 0 → DisjointRead err 4 (fs + 40) 8 ∧ DisjointRead err 4 (sp + 1848#64) 8
  /-- The error pointer remains in its slot. -/
  slot : readLE m (sp + 152#64) 8 = err
  /-- The saved version result indicates success. -/
  one : readLE m (sp + 66#64) 1 = 1
  /-- There is no push-data buffer to release. -/
  empty : readLE m (sp + 288#64) 8 = 0
  /-- The alternate stack is unallocated. -/
  alt : readLE m (sp + 320#64) 8 = 0
  /-- The alternate stack is empty. -/
  last : readLE m (sp + 328#64) 8 = 0

/-- The last successful iteration changes only the opcode position and
the optional error word. Reads outside those fields are unchanged. -/
theorem final_read (counter : DisjointRead (sp + 108#64) 4 a n)
    (safe : err ≠ 0 → DisjointRead err 4 a n) :
    readLE (reportSuccess (increment m sp) err) a n = readLE m a n := by
  unfold reportSuccess increment
  split
  · exact counter.read_store _ _
  · rename_i present
    rw [(safe present).read_store, counter.read_store]

/-- The status and counter stores preserve the interpreter's saved caller. -/
theorem retainedAfter {heap : Memory} (frame : ExitFrame p heap base sp fs ret err r)
    (kept : Retained p m sp fs ret r) :
    Retained p (reportSuccess (increment m sp) err) sp fs ret r := by
  apply kept.after
  · intro off lo hi
    apply final_read
    · apply DisjointRead.atOffsets
      intro i
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro present
      simpa using (frame.out present).2.field off.toNat 8 hi
  · exact final_read (frame.safe.storeField 108 4 (by decide)) (fun h => (frame.apart h).1)
  · exact final_read ((ret_apart sp).storeField 108 4 (by decide)) (fun h => (frame.apart h).2)

/-- With no bytes or pending conditionals left, the opcode position
advances once and execution reaches the success block. -/
theorem advanceBalanced (code : Mapped base body m) (ex : UserSpan p.executable base body.size)
    (target : (base + 8080).toNat < 2 ^ 47)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0) :
    ∃ rs flags, CheckedTrace p ⟨base + 723, regs, f, m, fs⟩
        ⟨base + 8080, rs, flags, increment m sp, fs⟩ ∧
      rs 4 = sp ∧ rs 5 = sp + 1840 := by
  obtain ⟨_, ⟨pc, rs, g, mem, seg⟩, loop, dest, same, tls, kept⟩ :=
    advance (fs := fs) (f := f) code bp access write target ex
  dsimp only at dest same tls kept
  rw [final, ite_eq_right (by omega), balanced, ite_eq_left rfl] at dest
  subst pc mem seg
  exact ⟨rs, g, loop, (kept 4 (by decide)).trans top, (kept 5 (by decide)).trans bp⟩

/-- The last balanced iteration with an arbitrary temporary buffer
updates the opcode position and reports success before deallocation. -/
theorem reportBalanced {buf : Word}
    (mapped : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (slot : readLE m (sp + 152#64) 8 = err) (one : readLE m (sp + 66#64) 1 = 1)
    (first : readLE m (sp + 288#64) 8 = buf) (alt : readLE m (sp + 320#64) 8 = 0)
    (last : readLE m (sp + 328#64) 8 = 0)
    (out : err ≠ 0 → Output p sp err 4)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0) :
    CheckedArrives p ⟨base + 723, regs, f, m, fs⟩
      (CleanupAt base fs sp buf (reportSuccess (increment m sp) err)) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped mapped 0 2048
  have ex := region_span exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨rs', flags', loop, newTop, newBp⟩ :=
    advanceBalanced (f := f) (fs := fs) code ex (exec.2 8080 (by decide +kernel)).1
      access write top bp final balanced
  have image := preserve loop mapped exec
  have current := preserve loop code ex
  obtain ⟨_, t, run, result⟩ :=
    succeedWith (buf := buf) (f := flags') (fs := fs) current image exec access newTop newBp
      (err := err) (by simp (disch := decide) only [increment, DisjointRead.read_field, slot])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, one])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, first])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, alt])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, last])
      out ex
  exact ⟨(exec.2 723 (by decide +kernel)).1, t, loop.trans run, result⟩

/-- After the combined limit passes, a balanced final iteration
increments the counter and returns success to the original caller. -/
theorem returns_balanced (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0) :
    Returns p ⟨base + 723, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
      t.mem = reportSuccess (increment m sp) err) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  obtain ⟨rs', flags', loop, newTop, newBp⟩ :=
    advanceBalanced (f := f) (fs := fs) code ex (frame.exec.2 8080 (by decide +kernel)).1
      frame.access frame.write top bp final balanced
  apply Returns.prepend loop
  have image := preserve loop frame.image frame.exec
  have current := preserve loop code ex
  obtain ⟨_, ⟨pc, rs'', flags'', mem, seg⟩, run, dest, _, saved, tls, cur, last, one, vec, eq⟩ :=
    succeed (f := flags') (fs := fs) current image frame.exec frame.access newTop newBp
      (err := err) (by simp (disch := decide) only [increment, DisjointRead.read_field, frame.slot])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, frame.one])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, frame.empty])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, frame.alt])
      (by simp (disch := decide) only [increment, DisjointRead.read_field, frame.last])
      frame.out ex
  dsimp only at dest saved tls cur last one vec eq
  subst pc mem seg
  exact Returns.prepend run (retire (preserve run current ex) frame.access frame.stack
    (retainedAfter frame frame.kept) saved cur last one vec ex)

/-- With at most 1000 main-stack items and no open conditionals, the
final push reaches RET with success, preserving the caller and writing
only the opcode count and the requested status. -/
theorem returns_last (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840)
    (stack : UserSpan p.readable arg 24) (ptr : readLE m (sp + 160#64) 8 = arg)
    (start : readLE m arg 8 = a)
    (finish : readLE m (arg + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (size : n ≤ 1000) (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0) :
    Returns p ⟨base + 638, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
      t.mem = reportSuccess (increment m sp) err) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have endAlt : readLE m (sp + 328#64) 8 = 0 + BitVec.ofNat 64 (24 * 0) := frame.last
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, test, dest, same, tls, kept⟩ :=
    limit (fs := fs) (f := f) code bp frame.access stack ptr start finish frame.alt endAlt
      (by omega) (by decide) (frame.exec.2 8016 (by decide +kernel)).1 ex
  dsimp only at dest same tls kept
  rw [ite_eq_right (by omega)] at dest
  subst pc mem seg
  apply Returns.prepend test
  exact returns_balanced frame ((kept 4 (by decide)).trans top) ((kept 5 (by decide)).trans bp)
    final balanced

end BtcLean.Impl.ISA.X86.Eval
