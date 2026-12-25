import BtcLean.Impl.ISA.X86.CheckSigOperand
import BtcLean.Impl.ISA.X86.WitnessProgramCall
import BtcLean.Impl.ISA.X86.WitnessProgramLeaveCode
import BtcLean.Impl.ISA.X86.WitnessScriptInterpret

/-!
  # The end of VerifyWitnessProgram on x86-64

  Checked claims:
  * The function returns its result and the status, and its caller's
    registers are restored.
  * A script outside its object goes back to the storage.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- What the caller of VerifyWitnessProgram provides. -/
structure ProgramSetting (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs : Word) (C : ProgramCall) : Prop where
  /-- The storage functions, the stack and the frame. -/
  fixed : FrameFixed p H lib S base fs programShape C.sp C.rest
  /-- The witness functions are mapped. -/
  linked : Linked p base
  /-- So is the interpreter. -/
  interpreter : Interpreter.Linked p base
  /-- The stack guard. -/
  guard : readLE base (fs + 40#64) 8 = C.guard
  /-- The caller is a user program. -/
  user : C.back.toNat < 2 ^ 47
  /-- The status pointer is not null. -/
  errSome : C.err ≠ 0
  /-- The flags are a 32-bit word. -/
  flagsWord : (C.flags.truncate 32).zeroExtend 64 = C.flags
  /-- The flag for minimal pushes is off. -/
  plain : C.flags &&& 64#64 = 0
  /-- The program. -/
  program : CheckSig.Operand p H S base C.program C.data C.hash

/-- The registers of the body. -/
structure ProgramSite (C : ProgramCall) (fs pc : Word) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = pc
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The stack pointer. -/
  top : v.regs 4 = C.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = C.sp + 720#64

/-- The state of the caller after VerifyWitnessProgram. -/
structure ProgramDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (fs : Word) (C : ProgramCall) (mine : List (Word × Nat)) (k : Nat)
    (value status : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (C.sp + 736#64) fs C.g C.back v
  /-- The return value. -/
  value : v.regs 0 = value
  /-- The status word. -/
  status : readLE v.mem C.err 4 = status
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (programShape.range C.sp :: C.rest) start v.mem news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs data value status code : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k cap : Nat} {bytes : List UInt8}
  {u : State} {post : State → Prop}

/-- The status can be stored. -/
theorem ProgramSetting.stored (world : ProgramSetting p H lib S base fs C) :
    UserSpan p.writable C.err 4 :=
  span_part world.fixed.ses.write (world.fixed.inside _ (List.mem_singleton_self _)) (by norm_num)

/-- With the result in its slot the function returns. -/
theorem programExit (world : ProgramSetting p H lib S base fs C)
    (site : ProgramSite C fs (programEntry + 317) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem
      ((56#64, 1, value) :: C.cells) [])
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have canary := (fixed.ses.canary h.work).trans world.guard
  have result : readLE u.mem (C.sp + 56#64) 1 = value := h.cells _ List.mem_cons_self
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, topT, keptT, tlsT, memT, valueT⟩ := programLeave (g := C.g) (f := f)
    linked fixed.room frame fixed.ses.tls canary (fun v mem => h.cells v (List.mem_cons_of_mem _
      (List.mem_of_mem_drop (i := 2) mem))) world.user
  obtain ⟨news, trail, -⟩ := h.trail
  exact .code path (next t ⟨⟨pcT, topT, keptT, tlsT, path.direction.trans df⟩,
    valueT.trans result, memT.symm ▸ code, memT.symm ▸ h.work, news, memT.symm ▸ trail⟩)

/-- The result slot is apart from the other variables. -/
private theorem result_apart : ∀ o ∈ [((56#64 : Word), 1)], ∀ z ∈ cellSlots C.cells,
    SlotsApart o z := by
  simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The variables lie in the frame. -/
theorem cells_fit : programShape.Fits (cellSlots C.cells) := by
  simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The result is stored. -/
private theorem storeResult {m : Memory} {blocks : List (Word × Nat)}
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells blocks)
    (low : (value.truncate 8).zeroExtend 64 = value) :
    FrameState H S base start programShape C.sp C.rest mine k (storeLE 1 m (C.sp + 56#64) value)
      ((56#64, 1, value) :: C.cells) blocks := by
  have keep : Changes ([] ++ spots C.sp [(56#64, 1)]) m (storeLE 1 m (C.sp + 56#64) value) :=
    StackReads.spot .refl _ (by decide)
  have next := h.store (rs := []) (os := [(56#64, 1)]) fixed keep (by simp) (by decide)
    result_apart cells_fit
  have cells : Cells (storeLE 1 m (C.sp + 56#64) value) C.sp ((56#64, 1, value) :: C.cells) :=
    List.forall_mem_cons.mpr ⟨(StackReads.one ..).trans low, next.cells⟩
  exact { next with cells }

/-- A status has been set and the result is false. -/
theorem programFail (world : ProgramSetting p H lib S base fs C) {r : Nat → Word} {m : Memory}
    (bad : ProgramBad r m fs C.sp C.err code u) (df : u.directionFlag = false)
    (top : r 4 = C.sp) (frame : r 5 = C.sp + 720#64) (low : (code.truncate 32).zeroExtend 64 = code)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) m (storeLE 4 m C.err code) :=
    storeLE_changes
  have h1 := h.store (rs := [(C.err, 4)]) (os := []) fixed keep (by
    simp only [List.forall_mem_singleton]
    exact ⟨(C.err, 4), by simp [ProgramCall.rest], .refl⟩) (by simp) (by simp) cells_fit
  have h2 := storeResult (value := 0) fixed h1 (by decide)
  rw [← bad.mem] at h2
  refine programExit world ⟨bad.pc, bad.tls, df, (bad.regs 4 (by decide)).trans top,
    (bad.regs 5 (by decide)).trans frame⟩ h2 ?_ next
  rw [bad.mem]
  refine Eq.trans ((storeLE_changes (n := 1)).read (.single ?_)) ((StackReads.four ..).trans low)
  exact ((fixed.apart (C.err, 4) (by simp [ProgramCall.rest])).mono (programShape.slots
    (os := [(56#64, 1)]) (by decide) _ (by simp [spots]))).reads

/-- ExecuteWitnessScript has returned its verdict. -/
theorem programReturn (world : ProgramSetting p H lib S base fs C)
    (pc : u.pc = programEntry + 1003) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp + 18446744073709551600#64) (frame : u.regs 5 = C.sp + 720#64)
    (value_ : u.regs 0 = value) (low : (value.truncate 8).zeroExtend 64 = value)
    (script : HeapScript u.mem (C.sp + 112#64) data cap bytes)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks data cap))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have small := script.short
  have field : readLE u.mem (C.sp + 140#64) 4 = word (sizeField cap bytes.length) := by
    rw [← script.field, BitVec.add_assoc]
    rfl
  have ptr : cap ≠ 0 → readLE u.mem (C.sp + 112#64) 8 = data := fun some => by
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline : cap = 0 → bytes.length ≤ 28 := fun none => by
    rcases script.form with ⟨short, -⟩ | ⟨some, -⟩ <;> omega
  have bound : sizeField cap bytes.length < 2 ^ 32 := by
    unfold sizeField
    split <;> omega
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, sizeT, memT⟩ := programResume (f := f) linked
    fixed.room top frame field bound
  rw [value_] at memT
  have h1 := storeResult fixed h low
  rw [← memT] at h1
  have keep : Changes (spots C.sp [(56#64, 1)]) m t.mem := by
    rw [memT]
    exact StackReads.spot .refl _ (by decide)
  have apartErr : Apart (C.sp + 56#64, 1) (C.err, 4) :=
    (fixed.apart (C.err, 4) (by simp [ProgramCall.rest])).mono (programShape.slots
      (os := [(56#64, 1)]) (by decide) _ (by simp [spots]))
  have code1 : readLE t.mem C.err 4 = status := (keep.read (.single apartErr.reads)).trans code
  have ptr1 : cap ≠ 0 → readLE t.mem (C.sp + 112#64) 8 = data := fun some =>
    (keep.read (.single (SlotsApart.spots (sp := C.sp) (r := (56#64, 1)) (s := (112#64, 8))
      (by decide)).reads)).trans (ptr some)
  have dfT := path.direction.trans df
  refine .code path ?_
  obtain ⟨pcU, r1, f1, m1, fsW⟩ := t
  dsimp only at *
  subst pcT tlsT
  obtain ⟨-, w, path, rest⟩ := programFree (f := f1) (fs := fsW)
    (world.linked.work fixed.ses h1.work) fixed.room topT frameT sizeT inline small ptr1
  have dfW := path.direction.trans dfT
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcW, tlsW, regsW, memW⟩ := rest
    subst none
    exact programExit world ⟨pcW, tlsW, dfW, regsW ▸ topT, regsW ▸ frameT⟩ (memW ▸ h1)
      (memW ▸ code1) next
  · rw [ite_eq_right none] at rest
    obtain ⟨call, block⟩ := rest
    have some : 28 < cap := by
      rcases script.form with ⟨-, -, zero, -⟩ | ⟨some, -⟩
      · exact absurd zero none
      · exact some
    rw [scriptBlocks_some some] at h1
    have above : Clearance programShape ((56#64, 1, value) :: C.cells) := by
      simp only [Clearance, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide
    have h2 := h1.call fixed above call
    refine h2.release fixed above call dfW (by decide) block fun v site keep h3 => ?_
    have kept := calleeSaved_all.mp site.kept
    refine programExit world ⟨site.pc, site.tls, site.direction, site.top, kept.2.1.trans frameT⟩
      h3 ?_ next
    have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
    have stack := fixed.inside _ own
    have gap {os : List (Word × Nat)} (fit : programShape.Fits os) :
        ∀ q ∈ spots C.sp os, Apart q (C.err, 4) := fun q mem =>
      (fixed.apart _ own).mono (programShape.slots fit q mem)
    refine (keep.read (h2.work.owned ⟨S, List.mem_cons_self, stack⟩) (Clear.apart
      (r := (C.err, 4)) (List.forall_mem_cons.mpr ⟨(h2.away stack _ List.mem_cons_self).symm,
        gap (by decide)⟩))).trans (((callChanges call).read (Clear.apart (r := (C.err, 4))
          (gap (by decide)))).trans code1)

end BtcLean.Impl.ISA.X86.Witness
