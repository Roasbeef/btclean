import BtcLean.Impl.ISA.X86.InterpreterEnterLocals
import BtcLean.Impl.ISA.X86.InterpreterEnterScript
import BtcLean.Impl.ISA.X86.InterpreterServices

/-!
  # The entry of EvalScript

  This names what a caller of EvalScript has to provide and joins the parts
  of the prologue.

  Checked claims:
  * Every call finds its script and stores its arguments.
  * A call with a nonempty script reaches the top of the loop with every
    local variable set.
  * The prologue changes only its frame, the status and the execution data.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

/-- A call of EvalScript. The caller owns the script stack. -/
structure EvalEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs : Word) (E : EvalCall) (exec out : Word) (cap : Nat) (rows : List StackRow)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = evalEntry
  /-- The stack pointer. -/
  top : u.regs 4 = E.sp + 1848#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = E.g j
  /-- The return address. -/
  link : readLE u.mem (E.sp + 1848#64) 8 = E.back
  /-- The first argument is the script stack. -/
  vecArg : u.regs 7 = E.vec
  /-- The second argument is the script. -/
  scriptArg : u.regs 6 = E.script
  /-- The third argument is the flag word. -/
  flagsArg : ((u.regs 2).truncate 32).zeroExtend 64 = E.flags
  /-- The fourth argument is the checker. -/
  checkerArg : u.regs 1 = E.checker
  /-- The fifth argument is the signature version. -/
  versionArg : ((u.regs 8).truncate 32).zeroExtend 64 = E.version
  /-- The sixth argument is the execution data. -/
  execArg : u.regs 9 = exec
  /-- The argument on the stack is the status pointer. -/
  errArg : readLE u.mem (E.sp + 1856#64) 8 = E.err
  /-- The frame and this argument lie on the shared stack. -/
  frame : Part (E.sp - BitVec.ofNat 64 65760, 65760 + 1856 + 8) S
  /-- The flag for minimal pushes is off. -/
  plain : E.flags &&& 64#64 = 0
  /-- The version is one of the three for scripts. -/
  versions : E.version = 0 ∨ E.version = 1 ∨ E.version = 3
  /-- The execution data lies on the shared stack. -/
  execInside : Part (exec, E.execSize) S
  /-- It is not in the frame. -/
  execApart : Apart E.range (exec, E.execSize)
  /-- It is not in the header of the script stack. -/
  execVec : Apart (exec, E.execSize) (E.vec, 24)
  /-- The local variables keep its address. -/
  execAt : E.exec = exec
  /-- The reader starts at the first byte. -/
  cursor : E.cursor = E.data
  /-- The caller lets the function change these blocks. -/
  blocks : ∀ b ∈ (exec, E.execSize) :: stackBlocks out cap rows, b ∈ E.blocks
  /-- The script stack. -/
  stack : StackVector u.mem E.vec out cap rows
  /-- Its elements are short. -/
  short : ∀ row ∈ rows, row.bytes.length ≤ 520
  /-- The storage. -/
  work : HeapWork H S base u.mem (stackBlocks out cap rows ++ mine) k

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs exec out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k cap : Nat} {rows : List StackRow} {u : State} {xs ys : List (Word × Nat × Word)}
  {os : List (Word × Nat)}

/-- The slots of the frame may be written. -/
theorem EvalCaller.slots (caller : EvalCaller p H lib S base m fs E)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
    ∀ q ∈ spots E.sp os, UserSpan p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact (caller.frame.room caller.ses (by decide)).store o.1 o.2 (fit o own)

/-- What the prologue may change. -/
def entryRanges (E : EvalCall) (exec : Word) : List (Word × Nat) :=
  (E.err, 4) :: (exec + 33#64, 1) :: (exec + 36#64, 4) :: spots E.sp [(0#64, 1856)]

/-- The prologue uses only the first 40 bytes of the execution data. -/
theorem EvalEntry.headInside (entry : EvalEntry p H S base fs E exec out cap rows mine k u) :
    Part (exec, 40) S := (Part.head E.execSize_ge).trans entry.execInside

/-- They are not in the frame. -/
theorem EvalEntry.headApart (entry : EvalEntry p H S base fs E exec out cap rows mine k u) :
    Apart E.range (exec, 40) := entry.execApart.mono_right (Part.head E.execSize_ge)

/-- The two changed fields of the execution data. -/
theorem execParts {n : Nat} (size : 40 ≤ n) :
    Part (exec + 33#64, 1) (exec, n) ∧ Part (exec + 36#64, 4) (exec, n) :=
  ⟨(Part.at_ (s := (exec, 40)) 33#64 1 (by simp)).trans (Part.head size),
    (Part.at_ (s := (exec, 40)) 36#64 4 (by simp)).trans (Part.head size)⟩

/-- All local variables at the top of the loop. -/
def entryCells (E : EvalCall) (g : Nat → Word) : List (Word × Nat × Word) :=
  (((openedCells g E.err E.guard E.back ++ [(168#64, 4, E.version), (66#64, 1, 1)]) ++
    scriptCells E.data E.code.length) ++ plainCells) ++ localCells E.sp

/-- Two lists of variables. -/
theorem Cells.append (h : Cells m a xs) (k : Cells m a ys) : Cells m a (xs ++ ys) :=
  fun v mem => (List.mem_append.mp mem).elim (h v) (k v)

/-- The script object is not changed in the frame. -/
private theorem objectKept {script data : Word} {n : Nat} {rs : List (Word × Nat)}
    (h : Core.Storage m script data n) (keep : Changes rs m heap)
    (clear : ∀ r ∈ rs, Apart r (script, 32)) : Core.Storage heap script data n := by
  have gap : Clear rs script 32 := Clear.apart (r := (script, 32)) clear
  have size := keep.read (gap.field 28 4 (by decide))
  have first := keep.read (a := script) (n := 8) (by simpa using gap.field 0 8 (by decide))
  unfold Core.Storage at h ⊢
  rw [show script + 28 = script + BitVec.ofNat 64 28 from rfl, size, first]
  exact h

/-- Slots of the frame are among the ranges of the prologue. -/
theorem entryParts (fit : ∀ o ∈ os, o.1.toNat + o.2 ≤ 1856) :
    ∀ r ∈ spots E.sp os, ∃ q ∈ entryRanges E exec, Part r q := by
  intro r mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact ⟨(E.sp + 0#64, 1856), by simp [entryRanges, spots],
    Part.offsets (by simpa using fit o own)⟩

/-- What the first part of the prologue sets. -/
def openCells (E : EvalCall) (g : Nat → Word) : List (Word × Nat × Word) :=
  (openedCells g E.err E.guard E.back ++ [(168#64, 4, E.version), (66#64, 1, 1)]) ++
    scriptCells E.data E.code.length

/-- The first part of the prologue stores the arguments and the version. It
does not depend on the length of the script. -/
theorem EvalEntry.arrives (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (caller : EvalCaller p H lib S base u.mem fs E)
    (statics : ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1)) :
    ∃ t, CheckedTrace p u t ∧ EvalSite fs E (evalEntry + 204) t ∧ Linked p t.mem ∧
      Changes (entryRanges E exec) u.mem t.mem ∧
      Cells t.mem E.sp (openedCells u.regs E.err E.guard E.back ++
        [(168#64, 4, E.version), (66#64, 1, 1)]) ∧
      Core.Storage t.mem E.script E.data E.code.length := by
  have room := caller.frame.room caller.ses (by decide)
  have room8 : StackRoom p 65760 1856 8 E.sp :=
    ⟨caller.frame.aligned, span_part caller.ses.read entry.frame (by decide : 67624 < 2 ^ 47),
      room.write⟩
  have linked := caller.linked.work caller.ses entry.work
  have fsAway := caller.ses.away.mono caller.frame.inside
  have canary := (caller.ses.canary entry.work).trans caller.guard
  have clear (os : List (Word × Nat)) (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) :
      ∀ q ∈ spots E.sp os, Apart q (E.script, 32) := fun q mem =>
    (caller.objectClear _ (by simp [EvalCall.ranges])).mono (E.slots fit q mem)
  have hit (o : Word) (i : Nat) (v : Word) {xs : List (Word × Nat × Word)} {heap : Memory}
      (cells : Cells heap E.sp xs) (mem : (o, i, v) ∈ xs) : readLE heap (E.sp + o) i = v :=
    cells _ mem
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcU, top, tls, df, saved, link, a7, a6, a2, a1, a8, a9, errArg, -, plain, versions,
    -, -, -, -, cursor, -, -, -, -⟩ := entry
  dsimp only at *
  subst pcU tls
  -- the registers and arguments
  obtain ⟨-, t1, path1, pc1, tls1, top1, frame1, script1, keep1, cells1⟩ := enterSave linked room8
    top caller.ses.tls fsAway.reads canary errArg link (f := f) (fs := fsV)
  have linked1 := linked.changes keep1 (caller.slots (os := bodySlots) (by decide))
  have total1 := keep1.parts (entryParts (E := E) (exec := exec) (by decide))
  have object1 := objectKept caller.object keep1 (clear bodySlots (by decide))
  simp only [openedCells, a7, a2, a1, a8, a9] at cells1
  have ready1 : ∀ g ∈ staticGuards, readLE t1.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 := fun g mem =>
    ⟨(total1.read (Clear.apart (r := (evalEntry + g, 1)) (statics g mem).2.2)).trans
      (statics g mem).1, (statics g mem).2.1⟩
  obtain ⟨pcA, r1, f1, m1, fs1⟩ := t1
  dsimp only at *
  subst pc1 tls1
  -- the static vectors
  obtain ⟨-, t2, path2, pc2, tls2, mem2, regs2⟩ := enterStatics linked1 ready1 (r := r1) (f := f1)
    (fs := fs1)
  have top2 := (regs2 4 (by decide)).trans top1
  have frame2 := (regs2 5 (by decide)).trans frame1
  have script2 := (regs2 12 (by decide)).trans (script1.trans a6)
  obtain ⟨pcB, r2, f2, m2, fs2⟩ := t2
  dsimp only at *
  subst pc2 tls2 mem2
  -- the version
  obtain ⟨-, t3, path3, pc3, tls3, top3, frame3, script3, keep3, cells3⟩ := enterVersion linked1
    room frame2 (hit 172#64 4 E.version cells1 (by simp)) versions (f := f2) (fs := fs2)
  have linked3 := linked1.changes keep3 (caller.slots (by decide))
  have total3 := total1.trans (keep3.parts (entryParts (E := E) (exec := exec) (by decide)))
  have object3 := objectKept object1 keep3 (clear _ (by decide))
  replace cells3 := Cells.append (cells1.changes keep3 (spots_apart (by
    simp only [cellSlots, List.map_cons, List.map_nil]
    decide))) cells3
  have path : CheckedTrace p _ _ := path1.trans (path2.trans path3)
  refine ⟨t3, path, ⟨pc3, top3.trans top2, frame3, script3.trans script2, tls3,
    path.direction.trans df⟩, linked3, total3, ?_, object3⟩
  simpa only [openedCells, a7, a2, a1, a8, a9] using cells3

/-- The first part of the prologue finds the script. -/
theorem EvalEntry.opens (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem fs E)
    (statics : ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1)) :
    ∃ t, CheckedTrace p u t ∧ EvalSite fs E (evalEntry + 335) t ∧ Linked p t.mem ∧
      Changes (entryRanges E exec) u.mem t.mem ∧ Cells t.mem E.sp (openCells E u.regs) := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨t3, path3, ⟨pc3, top3, frame3, script3, tls3, df3⟩, linked3, total3, cells3, object3⟩ :=
    entry.arrives fixed.toEvalCaller statics
  obtain ⟨pcC, r3, f3, m3, fs3⟩ := t3
  dsimp only at *
  subst pc3 tls3
  obtain ⟨-, t4, path4, pc4, tls4, top4, frame4, script4, keep4, cells4⟩ := enterScript linked3
    room frame3 script3 fixed.objectRead object3 fixed.fits
    (cells3 (168#64, 4, E.version) (by simp)) entry.versions fixed.short
    (cells3 (152#64, 8, E.err) (by simp [openedCells])) fixed.errSome (f := f3) (fs := fs3)
  have linked4 := linked3.changes keep4 (fixed.slots (by decide))
  have total4 := total3.trans (keep4.parts (entryParts (E := E) (exec := exec) (by decide)))
  replace cells4 := Cells.append (cells3.changes keep4 (spots_apart (by
    simp only [openedCells, cellSlots, List.map_append, List.map_cons, List.map_nil]
    decide))) cells4
  exact ⟨t4, path3.trans path4, ⟨pc4, top4.trans top3, frame4, script4.trans script3, tls4,
    path4.direction.trans df3⟩, linked4, total4, cells4⟩

/-- The stores to the status and the execution data are among the ranges of
the prologue. -/
theorem statusParts : ∀ r ∈ statusRanges E.err exec E.sp,
    ∃ q ∈ entryRanges E exec, Part r q :=
  List.forall_mem_cons.mpr ⟨⟨_, by simp [entryRanges], .refl⟩, List.forall_mem_cons.mpr
    ⟨⟨_, by simp [entryRanges], .refl⟩, List.forall_mem_cons.mpr
      ⟨⟨_, by simp [entryRanges], .refl⟩, entryParts (by decide)⟩⟩⟩

/-- These stores do not touch the variables of the first part. -/
theorem EvalEntry.statusAway (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base m fs E) {g : Nat → Word} :
    ∀ r ∈ statusRanges E.err exec E.sp,
      ∀ q ∈ spots E.sp (cellSlots (openCells E g)), Apart r q := by
  have fit : ∀ o ∈ cellSlots (openCells E g), (o.1 + 65760#64).toNat + o.2 ≤ 67616 := by
    simp only [openCells, openedCells, scriptCells, cellSlots, List.map_append, List.map_cons,
      List.map_nil]
    decide
  refine List.forall_mem_cons.mpr ⟨fun q mem => (fixed.errApart.mono (E.slots fit q mem)).symm,
    List.forall_mem_cons.mpr ⟨fun q mem => ((entry.headApart.mono (E.slots fit q mem)).mono_right
      (execParts le_rfl).1).symm, List.forall_mem_cons.mpr ⟨fun q mem =>
        ((entry.headApart.mono (E.slots fit q mem)).mono_right (execParts le_rfl).2).symm,
      spots_apart ?_⟩⟩⟩
  simp only [openCells, openedCells, scriptCells, cellSlots, List.map_append, List.map_cons,
    List.map_nil]
  decide

/-- The prologue leads to the top of the loop. It has marked that no
OP_CODESEPARATOR was reached. -/
theorem EvalEntry.reaches (entry : EvalEntry p H S base fs E exec out cap rows mine k u)
    (fixed : EvalFixed p H lib S base u.mem fs E) (nonempty : E.code ≠ [])
    (statics : ∀ g ∈ staticGuards, readLE u.mem (evalEntry + g) 1 = 1 ∧
      UserSpan p.readable (evalEntry + g) 1 ∧
      ∀ r ∈ entryRanges E exec, Apart r (evalEntry + g, 1)) :
    ∃ t, CheckedTrace p u t ∧ EvalSite fs E (evalEntry + 490) t ∧
      Changes (entryRanges E exec) u.mem t.mem ∧ Cells t.mem E.sp (entryCells E u.regs) ∧
      readLE t.mem (exec + 33#64) 1 = 1 ∧ readLE t.mem (exec + 36#64) 4 = 4294967295#64 := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨t4, path4, ⟨pc4, top4, frame4, script4, tls4, df4⟩, linked4, total4, cells4⟩ :=
    entry.opens fixed statics
  have hit (o : Word) (i : Nat) (v : Word) {xs : List (Word × Nat × Word)} {heap : Memory}
      (cells : Cells heap E.sp xs) (mem : (o, i, v) ∈ xs) : readLE heap (E.sp + o) i = v :=
    cells _ mem
  have execIn := entry.headInside
  have execApart := entry.headApart
  obtain ⟨pcD, r4, f4, m4, fs4⟩ := t4
  dsimp only at *
  subst pc4 tls4
  -- the status and the execution data
  have before : E.data.toNat < (E.data + word E.code.length).toNat := by
    have small := fixed.fits
    have bound := fixed.read.1
    have pos : 0 < E.code.length := List.length_pos_iff.mpr nonempty
    have last := (fixed.read.2 (E.code.length - 1) (by omega)).1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at last
    rw [BitVec.toNat_add, Counts.value (n := E.code.length) (by omega)]
    omega
  obtain ⟨-, t5, path5, pc5, tls5, top5, frame5, script5, keep5, ready, position,
    minimal⟩ := enterStatus linked4
    room frame4 (hit 152#64 8 E.err cells4 (by simp [openCells, openedCells]))
    (hit 80#64 8 exec cells4 (by simp [openCells, openedCells, entry.execArg]))
    (hit 104#64 4 E.flags cells4 (by simp [openCells, openedCells, entry.flagsArg])) entry.plain
    (hit 88#64 8 E.data cells4 (by simp [openCells, scriptCells]))
    (hit 144#64 8 _ cells4 (by simp [openCells, scriptCells])) before
    (span_part fixed.ses.write fixed.errInside (by decide : 4 < 2 ^ 47))
    (span_part fixed.ses.write execIn (by decide : 40 < 2 ^ 47)) fixed.errApart.symm.reads
    execApart.symm.reads (f := f4) (fs := fs4)
  have wide : ∀ q ∈ spots E.sp [((67#64 : Word), 5)], UserSpan p.writable q.1 q.2 :=
    fixed.slots (by decide)
  have linked5 := linked4.changes keep5 (List.forall_mem_cons.mpr
    ⟨span_part fixed.ses.write fixed.errInside (by decide : 4 < 2 ^ 47), List.forall_mem_cons.mpr
      ⟨span_part fixed.ses.write ((execParts le_rfl).1.trans execIn) (by decide : 1 < 2 ^ 47),
        List.forall_mem_cons.mpr ⟨span_part fixed.ses.write ((execParts le_rfl).2.trans execIn)
          (by decide : 4 < 2 ^ 47), wide⟩⟩⟩)
  have total5 := total4.trans (keep5.parts statusParts)
  have cells5 := Cells.append (cells4.changes keep5 (entry.statusAway fixed))
    minimal
  replace top5 := top5.trans top4
  replace script5 := script5.trans script4
  obtain ⟨pcE, r5, f5, m5, fs5⟩ := t5
  dsimp only at *
  subst pc5 tls5
  -- the counters and the pointers
  obtain ⟨-, t6, path6, pc6, tls6, top6, frame6, script6, keep6, cells6⟩ := enterLocals linked5
    room frame5 (f := f5) (fs := fs5)
  have total6 := total5.trans (keep6.parts (entryParts (E := E) (exec := exec) (by decide)))
  replace cells6 := Cells.append (cells5.changes keep6 (spots_apart (by
    simp only [openCells, openedCells, scriptCells, plainCells, cellSlots, List.map_append,
      List.map_cons, List.map_nil]
    decide))) cells6
  have still {q : Word × Nat} (part : Part q (exec, 40)) :
      Clear (spots E.sp localSlots) q.1 q.2 := Clear.apart fun r mem =>
    (execApart.mono (E.slots (by decide) r mem)).mono_right part
  have path : CheckedTrace p _ _ := path5.trans path6
  exact ⟨t6, path4.trans path, ⟨pc6, top6.trans top5, frame6, script6.trans script5, tls6,
    path.direction.trans df4⟩, total6, cells6,
    (keep6.read (still (execParts le_rfl).1)).trans ready,
    (keep6.read (still (execParts le_rfl).2)).trans position⟩

end BtcLean.Impl.ISA.X86.Interpreter
