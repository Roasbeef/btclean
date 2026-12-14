import BtcLean.Impl.ISA.X86.EvalVersion
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.Core.Output
import BtcLean.Impl.ISA.X86.GetOpPayload

/-!
  # Empty x86-64 interpreter work vectors

  Inline and external prevectors take separate paths to vector
  initialization. Both store the script cursors and use aligned
  stores to clear the temporary vector headers.

  Checked claims:
  * Both storage modes preserve the checker pointer.
  * Both representations bypass the size failure through 10,000 bytes.
  * The interpreter reaches the appropriate error pointer path with
    null work vector pointers and the saved version result intact.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp script err data first last : Word} {n : Nat}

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

/-- The interpreter stores the initial cursor, current cursor and end,
clears the work vectors and preserves the stack pointer, version and flags. -/
def Prepared (m heap : Memory) (sp err data first last : Word) : Prop :=
  Fields heap sp err data ∧ readLE heap (sp + 88#64) 8 = first ∧
  readLE heap (sp + 144#64) 8 = last ∧ readLE heap (sp + 184#64) 8 = first ∧
  Core.Output.Header heap (sp + 288#64) 0 0 0 ∧ readLE heap (sp + 320#64) 8 = 0 ∧
  readLE heap (sp + 328#64) 8 = 0 ∧ readLE heap (sp + 160#64) 8 = readLE m (sp + 160#64) 8 ∧
  readLE heap (sp + 168#64) 4 = readLE m (sp + 168#64) 4 ∧
  readLE heap (sp + 104#64) 4 = readLE m (sp + 104#64) 4

/-- The error pointer selects the next branch with all three live registers
and the initialized loop slots and checker pointer available. -/
def Positioned (base fs sp script err data first last : Word) (m : Memory) (t : State) : Prop :=
  t.pc = (if err = 0 then base + 886 else base + 335) ∧ Live sp script t.regs ∧
  t.fsBase = fs ∧ Framed m t.mem sp 1784 ∧ Prepared m t.mem sp err data first last ∧
  readLE t.mem (sp + 72#64) 8 = readLE m (sp + 72#64) 8

private theorem direct (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (live : Live sp script r)
    (args : Fields m sp err data)
    (load : readLE m (script + 28) 4 = word n) (small : n ≤ 28)
    (size : UserSpan p.readable (script + 28) 4)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩
      (Positioned base fs sp script err data script (script + word n) m) := by
  have initial : Framed m m sp 1784 := fun _ _ _ => rfl
  obtain ⟨stack, bp, ptr⟩ := live
  x86_block mapped
  have trim := GetOp.low (by omega : n < 2 ^ 32)
  simp only [zeroAdd, ptr, load, trim]
  refine ⟨size, ?_⟩
  have le : (word n).toNat ≤ 28 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact small
  rw [ite_eq_left (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    exact lt_or_eq_of_le le)]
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
  refine ⟨?_, _, .refl, rfl, ⟨stack, bp, ptr⟩, rfl, frame, ?_⟩
  · dsimp only
    split
    · exact (ex.2 886 small).1
    · exact (ex.2 335 (by omega)).1
  · dsimp only
    simp (disch := decide) only [Prepared, Fields, ptr,
      BitVec.add_comm (word n) script, Core.Output.Header, DisjointRead.read_field,
      Scan.read_eight, BitVec.add_assoc, BitVec.reduceAdd, and_true]
    exact args

private theorem passed (mapped : Mapped base body heap)
    (live : Live sp script r) (al : (r 0).truncate 8 = 1)
    (frame : Framed m heap sp 1784) (ready : Prepared m heap sp err data first last ∧
      readLE heap (sp + 72#64) 8 = readLE m (sp + 72#64) 8)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨if err = 0 then base + 2040 else base + 327, r, f, heap, fs⟩
      (Positioned base fs sp script err data first last m) := by
  have small : 886 < body.size := by decide +kernel
  unfold Positioned
  split
  · x86_block mapped
    rw [al, ite_eq_left (by decide)]
    exact ⟨(ex.2 886 small).1, _, .refl, rfl, live, rfl, frame, ready⟩
  · x86_block mapped
    rw [al, ite_eq_right (by decide)]
    exact ⟨(ex.2 335 (by omega)).1, _, .refl, rfl, live, rfl, frame, ready⟩

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

private theorem sizePassed (x y : Word) :
    ((((x &&& ~~~255 ||| 1) ||| (y &&& ~~~255 ||| 0)).truncate 32).zeroExtend 64).truncate 8
      = 1 := by
  bv_decide

private theorem external (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (live : Live sp script r)
    (args : Fields m sp err data)
    (load : readLE m (script + 28) 4 = word (n + 29)) (bound : n ≤ 10000)
    (size : UserSpan p.readable (script + 28) 4)
    (vec : UserSpan p.readable script 8) (start : readLE m script 8 = first)
    (ver : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩
      (Positioned base fs sp script err data first (first + word n) m) := by
  have initial : Framed m m sp 1784 := fun _ _ _ => rfl
  obtain ⟨stack, bp, ptr⟩ := live
  x86_block mapped
  have trim := GetOp.low (by omega : n + 29 < 2 ^ 32)
  simp only [zeroAdd, ptr, load, trim]
  refine ⟨size, ?_⟩
  obtain ⟨large, len⟩ := Core.Count.externalZ (by omega : n < 2 ^ 31)
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    exact fun h => (Nat.not_le.mpr large) (le_of_lt_or_eq h))]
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
  refine passed image ⟨stack, bp, ptr⟩ ?_ frame ?_ ex
  · have le : (word (n + 29)).toNat ≤ 10029 := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    simp (config := { decide := true }) only [put_apply, ↓reduceIte, trim]
    rw [ite_eq_left (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
      exact lt_or_eq_of_le le)]
    exact sizePassed _ _
  · unfold Core.Count.sx Core.Count.zx at len
    rw [BitVec.sub_eq_add_neg] at len
    simp (disch := decide) only [Prepared, Fields, Core.Output.Header, DisjointRead.read_field,
      Scan.read_eight, BitVec.add_assoc, BitVec.reduceAdd, addZero, start, and_true, true_and]
    refine ⟨args, ?_⟩
    exact congrArg (first + ·) len

/-- Any base script of at most 10,000 bytes reaches the error-pointer
branch with both cursors at the start and the correct end pointer. -/
theorem position (mapped : Mapped base body m)
    (safe : DisjointRead sp 1848 base body.size)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (aligned : sp.toNat % 16 = 0) (live : Live sp script r)
    (args : Fields m sp err data)
    (storage : Storage m script first n) (bound : n ≤ 10000)
    (size : UserSpan p.readable (script + 28) 4) (ptr : UserSpan p.readable script 8)
    (ver : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩
      (Positioned base fs sp script err data first (first + word n) m) := by
  rcases storage with ⟨load, small, rfl⟩ | ⟨load, start⟩
  · exact direct mapped safe access write aligned live args load small size ex
  · exact external mapped safe access write aligned live args load bound size ptr start ver ex

private theorem emptyReady
    (h : CheckedArrives p ⟨base + 204, r, f, m, fs⟩
      (Positioned base fs sp script err data first (first + word 0) m)) :
    CheckedArrives p ⟨base + 204, r, f, m, fs⟩ (fun t =>
      t.pc = (if err = 0 then base + 886 else base + 335) ∧ t.regs 4 = sp ∧
      t.regs 5 = sp + 1840 ∧ t.fsBase = fs ∧ Framed m t.mem sp 1784 ∧
      Ready t.mem sp err data) := by
  obtain ⟨ok, t, run, dest, ⟨top, bp, _⟩, tls, frame,
    ⟨args, start, stop, _, vec, alt, last, _⟩, _⟩ := h
  rw [show word 0 = 0 from rfl, addZero] at stop
  exact ⟨ok, t, run, dest, top, bp, tls, frame, args, start.trans stop.symm, vec.1, alt, last⟩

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
  · exact emptyReady (first := script) (direct (n := 0) mapped safe access write aligned live
      args zero (by decide) size ex)
  · exact emptyReady (first := readLE m script 8) (external (n := 0) mapped safe access write
      aligned live args zero (by decide) size vec rfl ver ex)

end BtcLean.Impl.ISA.X86.Eval
