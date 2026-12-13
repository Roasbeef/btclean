import BtcLean.Impl.ISA.X86.EvalVersion

/-!
  # Empty x86-64 interpreter work vectors

  Empty inline and external prevectors take separate paths to vector
  initialization. Both store equal script cursors and use aligned
  stores to clear the temporary vector headers.

  Checked claims:
  * Both empty representations bypass the size failure.
  * The interpreter reaches the appropriate error pointer path with
    null work vector pointers and the saved version result intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp script err data : Word}

/-- Empty scripts use zero in inline storage and 29 in external storage. -/
def Empty (p : Permissions) (m : Memory) (sp a : Word) : Prop :=
  UserSpan p.readable (a + 28) 4 ∧ DisjointRead sp 1848 (a + 28) 4 ∧
  (readLE m (a + 28) 4 = 0 ∨
    (readLE m (a + 28) 4 = 29 ∧ UserSpan p.readable a 8 ∧ DisjointRead sp 1848 a 8))

/-- The incoming cursor is equal to the stored end. Both vector
pointers used at cleanup are null. -/
def Ready (m : Memory) (sp err data : Word) : Prop :=
  Fields m sp err data ∧ readLE m (sp + 88#64) 8 = readLE m (sp + 144#64) 8 ∧
  readLE m (sp + 288#64) 8 = 0 ∧ readLE m (sp + 320#64) 8 = 0 ∧
  readLE m (sp + 328#64) 8 = 0

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem resume {addr : Word} {post : State → Prop}
    (mapped : Mapped base body m) (safe : DisjointRead sp 1848 base body.size)
    (frame : Framed m heap sp 1784)
    (run : Mapped base body heap →
      Framed m heap sp 1784 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped (fun i hi => le_trans (by decide : 1784 ≤ 1848) (safe i hi)) mapped) frame

local macro "normBp " bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$bp:term, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

local macro "saveField " image:ident safe:ident bp:ident write:ident : tactic =>
  `(tactic|
    (normBp $bp
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

private theorem align {off : Word} (aligned : sp.toNat % 16 = 0)
    (even : off.toNat % 16 = 0) : (sp + off).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]
  omega

local macro "clearVec " image:ident safe:ident bp:ident write:ident aligned:ident : tactic =>
  `(tactic|
    (normBp $bp
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     refine ⟨align $aligned (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       apply Framed.write
       · decide
       assumption
     intro current kept
     x86_block current))

private theorem direct (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (live : Live sp script r)
    (args : Fields m sp err data)
    (zero : readLE m (script + 28) 4 = 0) (size : UserSpan p.readable (script + 28) 4)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩ (fun t =>
      t.pc = (if err = 0 then base + 886 else base + 335) ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1784 ∧
      Ready t.mem sp err data) := by
  have initial : Framed m m sp 1784 := fun _ _ _ => rfl
  obtain ⟨stack, bp, ptr⟩ := live
  x86_block mapped
  simp only [zeroAdd, ptr, zero]
  refine ⟨size, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  normBp bp
  rw [args.1]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  iterate 5 saveField mapped safe bp write
  iterate 2 clearVec mapped safe bp write aligned
  normBp bp
  rename_i image frame
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ite_not]
  have small : 886 < body.size := by decide +kernel
  refine ⟨?_, _, .refl, rfl, stack, bp, rfl, frame, ?_⟩
  · dsimp only
    split
    · exact (ex.2 886 small).1
    · exact (ex.2 335 (by omega)).1
  · dsimp only
    rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 (0 : Word))) = 0 by decide, zeroAdd]
    simp (disch := decide) only [Ready, Fields, DisjointRead.read_field, Scan.read_eight,
      and_true]
    exact args

private theorem passed (mapped : Mapped base body heap)
    (stack : r 4 = sp) (bp : r 5 = sp + 1840) (al : (r 0).truncate 8 = 1)
    (frame : Framed m heap sp 1784) (ready : Ready heap sp err data)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨if err = 0 then base + 2040 else base + 327, r, f, heap, fs⟩ (fun t =>
      t.pc = (if err = 0 then base + 886 else base + 335) ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1784 ∧
      Ready t.mem sp err data) := by
  have small : 886 < body.size := by decide +kernel
  split
  · x86_block mapped
    rw [al, ite_eq_left (by decide)]
    exact ⟨(ex.2 886 small).1, _, .refl, rfl, stack, bp, rfl, frame, ready⟩
  · x86_block mapped
    rw [al, ite_eq_right (by decide)]
    exact ⟨(ex.2 335 (by omega)).1, _, .refl, rfl, stack, bp, rfl, frame, ready⟩

private theorem external (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (live : Live sp script r)
    (args : Fields m sp err data)
    (zero : readLE m (script + 28) 4 = 29) (size : UserSpan p.readable (script + 28) 4)
    (vec : UserSpan p.readable script 8)
    (ver : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩ (fun t =>
      t.pc = (if err = 0 then base + 886 else base + 335) ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1784 ∧
      Ready t.mem sp err data) := by
  have initial : Framed m m sp 1784 := fun _ _ _ => rfl
  obtain ⟨stack, bp, ptr⟩ := live
  x86_block mapped
  simp only [zeroAdd, ptr, zero]
  refine ⟨size, ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  normBp bp
  simp only [ptr, show script + 0 = script from BitVec.add_zero script]
  refine ⟨vec, Spend.xSlot access (by decide), ?_⟩
  clearVec mapped safe bp write aligned
  rw [ver]
  iterate 2 saveField mapped safe bp write
  normBp bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  simp (disch := decide) only [DisjointRead.read_field, args.1]
  iterate 3 saveField mapped safe bp write
  clearVec mapped safe bp write aligned
  rename_i image frame
  normBp bp
  simp only [beq_iff_eq]
  refine passed image ?_ ?_ ?_ frame ?_ ex
  · exact stack
  · exact bp
  · rfl
  · simp (disch := decide) only [Ready, Fields, DisjointRead.read_field, Scan.read_eight,
      and_true]
    exact ⟨args, (BitVec.add_zero _).symm⟩

/-- The inline and external empty representations both pass the size
test, initialize the vectors and reach the appropriate error path. -/
theorem setup (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (live : Live sp script r)
    (args : Fields m sp err data)
    (empty : Empty p m sp script)
    (ver : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩ (fun t =>
      t.pc = (if err = 0 then base + 886 else base + 335) ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1784 ∧
      Ready t.mem sp err data) := by
  obtain ⟨size, _, zero | ⟨zero, vec, _⟩⟩ := empty
  · exact direct mapped safe access write aligned live args zero size ex
  · exact external mapped safe access write aligned live args zero size vec ver ex

end BtcLean.Impl.ISA.X86.Eval
