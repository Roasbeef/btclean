import BtcLean.Impl.ISA.X86.VerifyBranches

/-!
  # Publishing the x86-64 short-script decision

  The success and unexpected-witness paths use separate copies of
  the status store and reload the same backup stack. Both paths then
  skip the deallocations for the empty program and backup vectors.

  Checked claims:
  * The optional status output receives zero or 42 as appropriate.
  * The main stack bounds and Boolean result reach the destructor.
  * Other writes stay within three temporary slots in the verifier.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {f : Flags}
  {base sp fs err first last : Word} {ok : Bool} {s : State}

/-- The status is SCRIPT_ERR_OK on success and SCRIPT_ERR_WITNESS_UNEXPECTED
on the failed witness check. -/
def finalCode (ok : Bool) : Word := if ok then 0 else 42

/-- The saved result register contains one on success and zero on failure. -/
def answer (ok : Bool) : Word := if ok then 1 else 0

/-- The backup stack is unallocated and the temporary witness program
has no payload to release. -/
def EmptyCopy (m : Memory) (sp : Word) : Prop :=
  readLE m (sp + 2016#64) 8 = 0 ∧ readLE m (sp + 2024#64) 8 = 0 ∧
  readLE m (sp + 2032#64) 8 = 0 ∧ readLE m (sp + 2048#64) 8 = 0

/-- A status write outside the verifier frame preserves the empty vectors. -/
theorem EmptyCopy.reported (copy : EmptyCopy m sp) (status : Status p sp err) (code : Word) :
    EmptyCopy (report m err code) sp := by
  simp (disch := decide) only [EmptyCopy, report_read status]
  exact copy

private theorem accept (mapped : Mapped base verdictCode m)
    (args : TemplateArgs sp err r) (status : Status p sp err)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1035, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1047 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = report m err 0) := by
  x86_block mapped
  simp only [args.1.2.2, beq_iff_eq, report]
  split
  · exact ⟨(ex.2 1047 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rename_i nz
  x86_block mapped
  simp only [args.1.2.2, VectorFrame.zeroAdd, VectorFrame.addZero]
  exact ⟨(status nz).1, (ex.2 1047 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

private theorem unexpected (mapped : Mapped base verdictCode m)
    (args : TemplateArgs sp err r) (status : Status p sp err)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1576, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1588 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = report m err 42) := by
  x86_block mapped
  simp only [args.1.2.2, beq_iff_eq, report]
  split
  · exact ⟨(ex.2 1588 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rename_i nz
  x86_block mapped
  simp only [args.1.2.2, VectorFrame.zeroAdd, VectorFrame.addZero]
  exact ⟨(status nz).1, (ex.2 1588 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

private def temp (m : Memory) (sp : Word) :=
  storeLE 8 (storeLE 8 m (sp + 1928#64) 0) (sp + 1912#64) 0

/-- The main stack and the result stay in callee-saved registers. -/
def Leaving (sp first last : Word) (ok : Bool) (r : Nat → Word) : Prop :=
  r 4 = sp + 1872 ∧ r 5 = sp + 2624 ∧ r 13 = first ∧ r 3 = last ∧ r 12 = answer ok

local macro "normBase " bp:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$bp:term, VectorFrame.zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd])

private theorem prepare (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (args : TemplateArgs sp err r) (start : r 0 = first) (stop : r 2 = last)
    (copy : EmptyCopy m sp) (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨if ok then base + 1047 else base + 1588, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1088 ∧ t.fsBase = fs ∧ Leaving sp first last ok t.regs ∧
      t.regs 14 = 0 ∧ t.mem = temp m sp) := by
  obtain ⟨⟨top, bp, status⟩, yes⟩ := args
  obtain ⟨a, b, c, _⟩ := copy
  cases ok
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    x86_block mapped
    normBase bp
    iterate 3 refine ⟨Spend.xSlot access (by decide), ?_⟩
    rw [a, b, c, start, stop]
    have save := Spend.xSlot (off := 1928#64) (n := 8) write (by decide)
    refine ⟨save, ?_⟩
    have image := Eval.mapStore (v := 0) mapped ex save
    x86_block image
    normBase bp
    have save2 := Spend.xSlot (off := 1912#64) (n := 8) write (by decide)
    refine ⟨save2, ?_⟩
  · have final := Eval.mapStore (v := 0) image ex save2
    x86_block final
    exact ⟨(ex.2 1088 (by decide +kernel)).1, _, .refl, rfl, rfl,
      ⟨top, bp, rfl, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨(ex.2 1088 (by decide +kernel)).1, _, .refl, rfl, rfl,
      ⟨top, bp, rfl, rfl, yes⟩, rfl, rfl⟩

/-- The verifier stores three null backup fields in the temporary area
before checking the main stack. -/
def released (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (temp m sp) (sp + 1952#64) 0

private theorem bypassCopy (mapped : Mapped base verdictCode (temp m sp))
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (leave : Leaving sp first last ok r) (empty : r 14 = 0)
    (program : readLE m (sp + 2048#64) 8 = 0)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p ⟨base + 1088, r, f, temp m sp, fs⟩ (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ Leaving sp first last ok t.regs ∧
      t.mem = released m sp) := by
  have bp := leave.2.1
  x86_block mapped
  normBase bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have zero : readLE (temp m sp) (sp + 2048#64) 8 = 0 := by
    simp (disch := decide) only [temp, DisjointRead.read_field, program]
  rw [zero, ite_eq_left (by decide)]
  x86_block mapped
  normBase bp
  have cap : readLE (temp m sp) (sp + 1912#64) 8 = 0 := Scan.read_eight ..
  rw [cap, empty, BitVec.sub_self]
  have save := Spend.xSlot (off := 1952#64) (n := 8) write (by decide)
  refine ⟨Spend.xSlot access (by decide), save, ?_⟩
  have image := Eval.mapStore (v := 0) mapped ex save
  x86_block image
  x86_block image
  normBase bp
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  have stop : readLE (storeLE 8 (temp m sp) (sp + 1952#64) 0) (sp + 1928#64) 8 = 0 := by
    simp (disch := decide) only [temp, DisjointRead.read_field, Scan.read_eight]
  rw [stop, empty, ite_eq_left (by decide)]
  x86_block image
  rw [empty, ite_eq_left (by decide)]
  exact ⟨(ex.2 750 (by decide +kernel)).1, _, .refl, rfl, rfl, leave, rfl⟩

/-- The three temporary stores stay between offsets 1912 and 1960. -/
theorem released_frame (m : Memory) (sp : Word) :
    Framed m (released m sp) (sp + 1912#64) 48 := by
  intro a n gap
  have last := gap.storeField 40 8 (by decide)
  have first := gap.storeField 16 8 (by decide)
  have cap : DisjointRead (sp + 1912#64) 8 a n :=
    fun i hi => le_trans (by decide : 8 ≤ 48) (gap i hi)
  rw [BitVec.add_assoc] at first last
  unfold released temp
  erw [last.read_store, cap.read_store, first.read_store]

private theorem record (mapped : Mapped base verdictCode m)
    (dec : Decision base sp fs err first last m ok s) (status : Status p sp err)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p s (fun t =>
      t.pc = (if ok then base + 1047 else base + 1588) ∧ t.fsBase = fs ∧
      t.regs = s.regs ∧ t.mem = report m err (finalCode ok)) := by
  obtain ⟨pc, regs, flags, mem, seg⟩ := s
  obtain ⟨addr, same, thread, args, _⟩ := dec
  dsimp only at addr same thread args ⊢
  subst pc mem seg
  cases ok
  · exact unexpected mapped args status ex
  · exact accept mapped args status ex

/-- The verifier reports zero or 42 according to the witness decision,
then skips both empty vectors and reaches the main stack destructor
with the result and vector bounds in callee-saved registers. -/
theorem publish (mapped : Mapped base verdictCode m)
    (access : UserSpan p.readable sp 2632) (write : UserSpan p.writable sp 2632)
    (status : Status p sp err) (copy : EmptyCopy m sp)
    (dec : Decision base sp fs err first last m ok s)
    (ex : UserSpan p.executable base verdictCode.size) :
    CheckedArrives p s (fun t =>
      t.pc = base + 750 ∧ t.fsBase = fs ∧ Leaving sp first last ok t.regs ∧
      t.mem = released (report m err (finalCode ok)) sp) := by
  obtain ⟨valid, ⟨pc, regs, fl, mem, seg⟩, path, addr, tls, old, same⟩ :=
    record mapped dec status ex
  dsimp only at addr tls old same
  subst pc seg regs mem
  obtain ⟨_, _, _, args, start, stop⟩ := dec
  have now := report_mapped status mapped ex (finalCode ok)
  have still := copy.reported status (finalCode ok)
  obtain ⟨_, ⟨pc, rs, g, heap, seg⟩, run, dest, thread, leave, zero, changes⟩ :=
    prepare (ok := ok) (f := fl) (fs := fs) now access write args start stop still ex
  dsimp only at dest thread leave zero changes
  subst pc seg heap
  obtain ⟨_, t, done, post⟩ :=
    bypassCopy (fs := fs) (f := g) (Eval.preserve run now ex)
      access write leave zero still.2.2.2 ex
  exact ⟨valid, t, path.trans (run.trans done), post⟩

end BtcLean.Impl.ISA.X86.Verify
