import BtcLean.Impl.ISA.RV64.CoreBytesInput
import BtcLean.Impl.ISA.RV64.CoreExecuteVerdict
import BtcLean.Impl.ISA.RV64.CoreProgramCallCode

/-!
  # The end of VerifyWitnessProgram on RV64

  Checked claims:
  * The function returns its result and the status, and its caller's
    registers are restored.
  * A script outside its object goes back to the storage.
  * A witness script with another hash is an error.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs StaticWord thirdAt third mostAt most spanAt spanThird)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- What the caller of VerifyWitnessProgram provides. -/
structure ProgramSetting (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (C : ProgramCall) : Prop where
  /-- The storage functions, the stack and the frame. -/
  fixed : FrameFixed p H lib S base C.cell programShape C.sp C.rest
  /-- The witness functions are mapped. -/
  linked : Linked p base
  /-- So is the interpreter. -/
  interpreter : CoreEval.Linked p base
  /-- The stack guard. -/
  guard : readLE base C.cell 8 = C.guard
  /-- The return address is even. -/
  back : C.back.toNat % 2 = 0
  /-- The status pointer is not null. -/
  errSome : C.err ≠ 0
  /-- The status word is aligned. -/
  errEven : C.err.toNat % 4 = 0
  /-- The flag for minimal pushes is off. -/
  plain : C.flags &&& 64#64 = 0
  /-- The program. It may lie in the frame of the caller. -/
  program : BytesInput p H start (programShape.range C.sp :: C.rest) C.program C.data C.hash
  /-- The constant for the length of a vector. -/
  third : StaticWord p H S base thirdAt 8 third
  /-- The constant for the distance between two headers. -/
  span : StaticWord p H S base spanAt 8 spanThird
  /-- The largest number of elements of the script stack. -/
  most : StaticWord p H S base mostAt 8 most

/-- The state of the caller after VerifyWitnessProgram. -/
structure ProgramDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (C : ProgramCall) (mine : List (Word × Nat)) (k : Nat)
    (value status : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (C.sp + 800#64) C.g C.back v
  /-- The return value. -/
  value : v.regs 10 = value
  /-- The status word. -/
  status : readLE v.mem C.err 4 = status
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H (programShape.range C.sp :: C.rest) start v.mem news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {data src value status w : Word} {C : ProgramCall}
  {mine blocks : List (Word × Nat)} {k cap : Nat} {bytes : List UInt8}
  {u : State} {post : State → Prop}

/-- The status word belongs to the caller. -/
theorem errRest : (C.err, 4) ∈ C.rest := List.mem_singleton_self _

/-- The status can be stored. -/
theorem ProgramSetting.stored (world : ProgramSetting p H lib S base start C) :
    DataAccess p.writable C.err 4 :=
  ⟨world.errEven, (world.fixed.ses.stack (r := (C.err, 4)) (world.fixed.inside _ errRest)).2⟩

/-- The guard and its pointer as the function sees them. -/
theorem ProgramSetting.seen (world : ProgramSetting p H lib S base start C)
    (work : HeapWork H S base m mine k) :
    GuardSeen p m (C.sp - BitVec.ofNat 64 67696) (67696 + 800) C.cell C.guard :=
  world.guard ▸ world.fixed.frame.seen world.fixed.ses work

/-- With the result in S7 the function returns. -/
theorem programExit (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.leaving value) (programEntry + 278) u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells [])
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have seen := world.seen h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, siteT, valueT, memT⟩ := programLeave linked fixed.room hold seen h.cells
    world.back
  obtain ⟨news, trail, -⟩ := h.trail
  exact .code path (next t ⟨siteT, valueT, memT.symm ▸ code, memT.symm ▸ h.work, news,
    memT.symm ▸ trail⟩)

/-- The status word may be stored. -/
theorem storeStatus (world : ProgramSetting p H lib S base start C)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells blocks)
    (same : heap = storeLE 4 m C.err w) :
    FrameState H S base start programShape C.sp C.rest mine k heap C.cells blocks := by
  subst same
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) m (storeLE 4 m C.err w) := by
    simpa [spots] using storeLE_changes
  exact h.store world.fixed keep (List.forall_mem_singleton.mpr
    ⟨_, List.mem_append_left _ errRest, .refl⟩) (by simp [FrameShape.Fits]) (by simp)
    program_clear.fits

/-- A status has been set and the result is false. -/
theorem programFail (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.leaving 0) (programEntry + 278) u)
    (same : u.mem = storeLE 4 m C.err status)
    (low : (status.truncate 32).zeroExtend 64 = status)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells [])
    (next : ∀ v, ProgramDone p H S base start C mine k 0 status v → Served p lib post v) :
    Served p lib post u :=
  programExit world site (storeStatus world h same) (same ▸ status_read low) next

/-- The script object is apart from the status word. -/
private theorem scriptStatus (world : ProgramSetting p H lib S base start C)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells
      (scriptBlocks data cap))
    (script : HeapScript m (C.sp + 152#64) data cap bytes) (same : heap = storeLE 4 m C.err w) :
    HeapScript heap (C.sp + 152#64) data cap bytes := by
  subst same
  have fixed := world.fixed
  have object : Apart (C.err, 4) (C.sp + 152#64, 32) :=
    ((fixed.apart _ errRest).mono (programShape.slots (os := [(152#64, 32)]) (by decide) _
      (by simp [spots]))).symm
  refine script.after storeLE_changes (.single object.reads) ?_
  rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
  · exact .single (object.mono_right (.head (by omega))).reads
  · exact .single ((h.away (fixed.inside _ errRest) (data, cap) (by
      simp [scriptBlocks_some some])).mono_right (.head block.fits)).reads

/-- The size field of the script as the frame has it. -/
theorem fieldAt (script : HeapScript m (C.sp + 152#64) data cap bytes)
    (small : bytes.length ≤ 32768) :
    readLE m (C.sp + 180#64) 4 = word (sizeField cap bytes.length) ∧
      sizeField cap bytes.length < 2 ^ 31 := by
  constructor
  · rw [← script.field, BitVec.add_assoc]
    rfl
  · unfold sizeField
    split <;> omega

/-- The result and the status are known. The script goes back to the storage
and the function returns. -/
theorem programRelease (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.leaving value) (programEntry + 262) u)
    (size : u.regs 14 = word (sizeField cap bytes.length))
    (script : HeapScript u.mem (C.sp + 152#64) data cap bytes)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks data cap))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have small := script.short
  have ptr : cap ≠ 0 → readLE u.mem (C.sp + 152#64) 8 = data := fun some => by
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline : cap = 0 → bytes.length ≤ 28 := fun none => by
    rcases script.form with ⟨short, -⟩ | ⟨some, -⟩ <;> omega
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨w, path, regs, same, rest⟩ := programFree linked fixed.room hold size inline
    (by omega) ptr
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at rest
    subst none
    exact programExit world ⟨rest, regs⟩ (same.symm ▸ h) (same.symm ▸ code) next
  · rw [ite_eq_right none] at rest
    obtain ⟨pcW, link, block⟩ := rest
    have some : 28 < cap := by
      rcases script.form with ⟨-, -, zero, -⟩ | ⟨some, -⟩
      · exact absurd zero none
      · exact some
    rw [scriptBlocks_some some] at h
    rw [← same] at h code
    refine h.release fixed program_clear ⟨pcW, rfl, link, (leavingRegs regs).1, fun _ _ => rfl⟩
      (by decide) block fun v site keep h3 => ?_
    exact programExit world ⟨site.pc, returnRegs regs site leavingOwn⟩ h3
      ((h.caller (rs := [(data, cap)]) (os := callSlots) fixed keep (by simp) fixed.calls
        errRest).trans code) next

/-- ExecuteWitnessScript has returned its verdict. -/
theorem programReturn (world : ProgramSetting p H lib S base start C)
    (pc : u.pc = programEntry + 838) (hold : Regs (C.ground src) u.regs)
    (result : u.regs 10 = value)
    (script : HeapScript u.mem (C.sp + 152#64) data cap bytes) (small : bytes.length ≤ 32768)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks data cap))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨field, bound⟩ := fieldAt script small
  obtain ⟨pcU, r, m⟩ := u
  dsimp only at *
  subst pc result
  obtain ⟨t, path, pcT, regs, size, same⟩ := programResume linked fixed.room hold field bound
  exact .code path (programRelease world ⟨pcT, regs⟩ size (same.symm ▸ script) (same.symm ▸ h)
    (same.symm ▸ code) next)

/-- The witness script has another hash. -/
theorem programMismatch (world : ProgramSetting p H lib S base start C)
    (site : VerifySite (C.leaving 0) (programEntry + 262) u)
    (size : u.regs 14 = word (sizeField cap bytes.length))
    (same : u.mem = storeLE 4 m C.err 39#64)
    (script : HeapScript m (C.sp + 152#64) data cap bytes)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells
      (scriptBlocks data cap))
    (next : ∀ v, ProgramDone p H S base start C mine k 0 39 v → Served p lib post v) :
    Served p lib post u :=
  programRelease world site size (scriptStatus world h script same) (storeStatus world h same)
    (same ▸ status_read (by decide)) next

end BtcLean.Impl.ISA.RV64.CoreWitness
