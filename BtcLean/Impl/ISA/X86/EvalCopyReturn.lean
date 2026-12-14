import BtcLean.Impl.ISA.X86.EvalCopy
import BtcLean.Impl.ISA.X86.EvalPositiveReturn

/-!
  # A single OP_0 in the x86-64 interpreter

  The reader places three null pointers in the data vector. With
  MINIMALDATA off, the interpreter copies this vector into the first
  stack slot and leaves no temporary allocation to release.

  Checked claims:
  * The OP_0 dispatch preserves the original script pointer.
  * The copy path joins the stack limit check with one main item.
  * Up to 1,000 main entries pass this test with the script pointer intact.
  * EvalScript returns success with one empty element and the caller
    registers restored. The only external request allocates 24 bytes.
  * The stack agrees with the independent base evaluator.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead Effects effects)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {r regs : Nat → Word} {f : Flags}
  {m : Memory} {base low sp stack fs err canary ret data stop fresh : Word}
  {response : State → Option State}

/-- With at most 1,000 main entries and an empty alternate stack, the
copy return reaches the opcode position update with R12 unchanged. -/
theorem passBounded {n : Nat} {limit : Word} (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (alt : readLE m (sp + 320#64) 8 = 0) (endAlt : readLE m (sp + 328#64) 8 = 0)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (saved : regs 3 = stack)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + BitVec.ofNat 64 (24 * n)) limit)
    (bound : n ≤ 1000)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1) :
    ∃ t, CheckedTrace p ⟨base + 1094 + 1017, regs, f, m, fs⟩ t ∧
      t.pc = base + 723 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 12 = regs 12 ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 := by
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 1094 1190
  have ex := region_span exec fits
  rw [← handler_eq] at code ex
  have offset : base + BitVec.ofNat 64 1094 + -410 = base + 684 := by
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, path, dest, tls, same, cur, fp, count, last, first,
      script⟩ :=
    copiedDepth (f := f) (fs := fs) code top bp saved access write active
      alt endAlt read header (by omega)
      (by rw [offset]; exact (exec.2 684 (by decide +kernel)).1) ex
  dsimp only at dest tls same cur fp count last first script
  rw [offset] at dest
  subst pc seg mem
  have fits' : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have next := region_mapped image 0 2048
  have fetch := region_span exec fits'
  rw [BitVec.add_zero, ← body_eq] at next fetch
  obtain ⟨_, t, run, pc, tls, mem, top, active, obj⟩ :=
    copyLimitBounded (fs := fs) (f := flags) next cur fp count bound last first fetch
  exact ⟨t, path.trans run, pc, tls, mem, obj.trans script, top, active⟩

/-- A singleton main stack and null alternate stack pass the
combined size limit after the checked copy helper returns. -/
theorem passLimit (image : Mapped base coreAMD64EvalScript m)
    (exec : UserSpan p.executable base coreAMD64EvalScript.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (alt : readLE m (sp + 320#64) 8 = 0) (endAlt : readLE m (sp + 328#64) 8 = 0)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (saved : regs 3 = stack)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1) :
    ∃ t, CheckedTrace p ⟨base + 1094 + 1017, regs, f, m, fs⟩ t ∧
      t.pc = base + 723 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840 := by
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped image 1094 1190
  have ex := region_span exec fits
  rw [← handler_eq] at code ex
  have offset : base + BitVec.ofNat 64 1094 + -410 = base + 684 := by
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, path, dest, tls, same, cur, fp, one, last, first⟩ :=
    copied (f := f) (fs := fs) code top bp saved access write active
      alt endAlt read header
      (by rw [offset]; exact (exec.2 684 (by decide +kernel)).1) ex
  dsimp only at dest tls same cur fp one last first
  rw [offset] at dest
  subst pc seg mem
  have fits' : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have next := region_mapped image 0 2048
  have fetch := region_span exec fits'
  rw [BitVec.add_zero, ← body_eq] at next fetch
  obtain ⟨_, t, run, state⟩ :=
    copyLimit (fs := fs) (f := flags) next cur fp one last first fetch
  exact ⟨t, path.trans run, state⟩

/-- The element count computed on the copy path satisfies the limit.
At the end of the program the linked interpreter returns true and
restores the caller's registers. -/
theorem finish (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (saved : regs 3 = stack)
    (read : UserSpan p.readable stack 24)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (final : readLE m (sp + 184#64) 8 = readLE m (sp + 144#64) 8)
    (balanced : (readLE m (sp + 96#64) 4).truncate 32 = 0) :
    Returns p ⟨base + 1094 + 1017, regs, f, m, fs⟩ (fun t =>
      t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
      t.mem = reportSuccess (increment m sp) err) := by
  obtain ⟨⟨pc, rs, flags, mem, seg⟩, path, dest, tls, same, top', bp'⟩ :=
    passLimit (f := f) (fs := fs) frame.image frame.exec frame.access frame.write frame.alt
      frame.last top bp saved read header active
  dsimp only at dest tls same top' bp'
  subst pc seg mem
  exact Returns.prepend path (returns_balanced frame top' bp' final balanced)

/-- The position increment and optional status write preserve both
the main stack and its empty item. -/
theorem clearStack (reserved : LiveExit live base sp stack err)
    (element : StackMove.Allocation live p fresh)
    (header : Output.Header m stack fresh (fresh + 24) (fresh + 24))
    (item : Output.Header m fresh 0 0 0) :
    Output.Header (reportSuccess (increment m sp) err) stack fresh (fresh + 24) (fresh + 24) ∧
    Output.Holds (reportSuccess (increment m sp) err) fresh 0 0 [] := by
  have main := reserved.away.flip.storeField 108 4 (by decide)
  have vec := (element.apart (reserved.frame.field 108 4 (by decide))).flip
  refine ⟨header.after ?_, item.after ?_, fun i hi => by simp at hi⟩
  · intro i hi
    exact final_read (main.field i 8 hi) (fun h => (reserved.status h).2.field i 8 hi)
  · intro i hi
    exact final_read (vec.field i 8 hi)
      (fun h => (element.apart (reserved.status h).1).flip.field i 8 hi)

/-- The new stack holds one empty element. Live reads outside the
frames and stack header see the execution data and status writes. -/
def Success (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret fresh : Word) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
  StackMove.Allocation live p fresh ∧
  Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh 0 0 [] ∧ Effects live r low sp err m t.mem

/-- An active OP_0 reaches the copy branch while retaining the
script object for any further reader calls. -/
theorem dispatchWithScript (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = 0)
    (item : Output.Header m (sp + 288#64) 0 0 0) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 + 627 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840 ∧ t.regs 12 = regs 12) := by
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped frame.image 0 2048
  have ex := region_span frame.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520 := by
    have last := item.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at last
    rw [item.1, last]
    decide
  obtain ⟨valid, t, path, dest, _, tls, same, keep⟩ :=
    afterRead (n := 0) (fs := fs) (f := f) code bp frame.access success version active
      size op (by decide) ex
  refine ⟨valid, t, path, ?_, tls, same, (keep 4 (by decide) (by decide) (by decide)).trans top,
    (keep 5 (by decide) (by decide) (by decide)).trans bp, keep 12 (by decide) (by decide)
      (by decide)⟩
  rw [dest, BitVec.add_assoc]
  rfl

/-- The active OP_0 branch reaches the copy path without changing
memory. This only requires a successful read of the first byte. -/
theorem dispatch (frame : ExitFrame p m base sp fs ret err r)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (success : regs 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (op : readLE m (sp + 180#64) 4 = 0)
    (item : Output.Header m (sp + 288#64) 0 0 0) :
    CheckedArrives p ⟨base + 533, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 + 627 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 5 = sp + 1840) := by
  obtain ⟨initial, t, path, addr, seg, out, cur, fp, _⟩ :=
    dispatchWithScript (f := f) frame top bp success version active op item
  exact ⟨initial, t, path, addr, seg, out, cur, fp⟩

/-- One OP_0 succeeds in the base interpreter, leaving an empty item.
All call arguments and both return addresses follow from the entry
state, the loaded code and the checked instruction traces. -/
theorem returns_zero (prog : Program p m base sp fs err canary ret r data stop [0])
    (off : (r 2).truncate 32 &&& 64 = 0)
    (reserved : LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (empty : Output.Header m (r 7) 0 0 0)
    (separate : Eval.Outside err (r 9) (r 7) 24)
    (runtime : StackCopy.Runtime p live response (base + 1094 + -0x677e6) (low + 16)
      ⟨base, r, f, m, fs⟩) :
    ∃ before after fresh,
      Via p live response (base + 1094) low fresh ⟨base, r, f, m, fs⟩ before ∧
      firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
      CheckedStep p before after ∧
      Success p live r m low sp fs err ret fresh after := by
  obtain ⟨_, ⟨pc, rs, flags, mem, seg⟩, run, ⟨site, tls, ⟨top, bp, _⟩, ok, cursor, code,
      item, depth, active, minimal, last, stack, ver, refs⟩, frame, exit⟩ :=
    firstToken (f := f) prog (by simp) (.inl rfl)
  dsimp only at site tls top bp ok cursor code item depth active minimal last stack ver refs
  dsimp only at frame exit
  subst pc seg
  obtain ⟨_, ⟨pc, rs', g, mem', seg⟩, branch, dest, thread, same, cur, fp⟩ :=
    dispatch (f := flags) exit top bp ok ver active code item
  dsimp only at dest thread same cur fp
  subst pc seg mem'
  have prefixRun := run.trans branch
  have below := env.key.2.2.2.1
  have key : readLE mem (fs + 40) 8 = readLE m (fs + 40) 8 := by
    rw [frame _ _ (childGap env.depth below) exit.safe, pending_read m prog.caller.2.2.1]
  have resources := env.after prefixRun key
  have init := stackAfterRead frame env.depth env.output.2.2.2 reserved.away separate empty
  have fits : 1094 + 1190 ≤ coreAMD64EvalScript.size := by decide +kernel
  have mapped := region_mapped exit.image 1094 1190
  have ex := region_span exit.exec fits
  rw [← handler_eq] at mapped ex
  obtain ⟨⟨pc, rs'', flags', out, seg⟩, fresh, via, site, tls, top', bp', saved, alloc,
      vector, header, keep⟩ :=
    insert (response := response) (f := g) mapped ex resources reserved cur fp exit.access
      (minimal.trans off) stack refs.2.2 init item (fun s path => runtime s (prefixRun.trans path))
  dsimp only at site tls top' bp' saved vector header keep
  subst pc seg
  have later := transfer exit reserved env.depth
    ⟨env.key.1, below, exit.safe.storeField 352 24 (by decide)⟩ env.key.2.2.2.2
    (via.mapped exit.image exit.exec reserved.image) keep
  have slot := keep.slot reserved env.depth
  have endPtr : data + 1 = stop := by
    have distance := prog.view.distance
    change stop - data = 1 at distance
    rw [← distance, BitVec.add_comm, BitVec.sub_add_cancel]
  have atEnd := (slot 184#64 8 (by decide) (by decide)).trans
    (cursor.trans (endPtr.trans (last.symm.trans (slot 144#64 8 (by decide) (by decide)).symm)))
  have zero := congrArg (BitVec.truncate 32) (slot 96#64 4 (by decide) (by decide))
  have on := congrArg (BitVec.truncate 32) (slot 112#64 4 (by decide) (by decide))
  obtain ⟨before, after, path, dec, step, addr, thread, restored, success, done⟩ :=
    finish (f := flags') later top' bp' saved env.output.2.1 header
      (on.trans active) atEnd (zero.trans depth)
  obtain ⟨main, emptyItem⟩ := clearStack reserved alloc header vector
  refine ⟨before, after, fresh, (via.prepend prefixRun).append path, dec, step, addr, thread,
    restored, success, alloc, ?_⟩
  rw [done]
  exact ⟨main, emptyItem, effects env.depth frame keep⟩

/-- The singleton result matches the base evaluator for every choice
of flags and signature checker. -/
theorem Success.refines {t : State} (ok : Success p live r m low sp fs err ret fresh t)
    (flags : Script.Flags) (checker : Script.SignatureChecker) :
    Script.eval flags .base checker 0 [0] [] = .ok [[]] ∧
      Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds t.mem fresh 0 0 [] := by
  obtain ⟨_, _, _, _, _, header, item, _⟩ := ok
  exact ⟨Script.Interpreter.eval_directPush (data := []) (by decide) (by decide), header, item⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
