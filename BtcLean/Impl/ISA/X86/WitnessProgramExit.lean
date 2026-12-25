import BtcLean.Impl.ISA.X86.BytesInput
import BtcLean.Impl.ISA.X86.WitnessProgramCall
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode
import BtcLean.Impl.ISA.X86.WitnessProgramLeaveCode
import BtcLean.Impl.ISA.X86.WitnessScriptInterpret

/-!
  # The end of VerifyWitnessProgram on x86-64

  Checked claims:
  * The function returns its result and the status, and its caller's
    registers are restored.
  * A script outside its object goes back to the storage.
  * A witness script with another hash is an error.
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
    (base start : Memory) (fs : Word) (C : ProgramCall) : Prop where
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
  /-- The program. It may lie in the frame of the caller. -/
  program : BytesInput p H start (programShape.range C.sp :: C.rest) C.program C.data C.hash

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
theorem ProgramSetting.stored (world : ProgramSetting p H lib S base start fs C) :
    UserSpan p.writable C.err 4 :=
  span_part world.fixed.ses.write (world.fixed.inside _ (List.mem_singleton_self _)) (by norm_num)

/-- With the result in its slot the function returns. -/
theorem programExit (world : ProgramSetting p H lib S base start fs C)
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

/-- A status and the result have been set. -/
theorem programSet (world : ProgramSetting p H lib S base start fs C) {m : Memory}
    (site : ProgramSite C fs (programEntry + 317) u)
    (mem : u.mem = storeLE 1 (storeLE 4 m C.err code) (C.sp + 56#64) value)
    (low : (code.truncate 32).zeroExtend 64 = code)
    (byte : (value.truncate 8).zeroExtend 64 = value)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) m (storeLE 4 m C.err code) :=
    storeLE_changes
  have h1 := h.store (rs := [(C.err, 4)]) (os := []) fixed keep (by
    simp only [List.forall_mem_singleton]
    exact ⟨(C.err, 4), by simp [ProgramCall.rest], .refl⟩) (by simp) (by simp) cells_fit
  have h2 := storeResult fixed h1 byte
  rw [← mem] at h2
  refine programExit world site h2 ?_ next
  rw [mem]
  refine Eq.trans ((storeLE_changes (n := 1)).read (.single ?_)) ((StackReads.four ..).trans low)
  exact ((fixed.apart (C.err, 4) (by simp [ProgramCall.rest])).mono (programShape.slots
    (os := [(56#64, 1)]) (by decide) _ (by simp [spots]))).reads

/-- A status has been set and the result is false. -/
theorem programFail (world : ProgramSetting p H lib S base start fs C) {r : Nat → Word} {m : Memory}
    (bad : ProgramBad r m fs C.sp C.err code u) (df : u.directionFlag = false)
    (top : r 4 = C.sp) (frame : r 5 = C.sp + 720#64) (low : (code.truncate 32).zeroExtend 64 = code)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k 0 code v → Served p lib post v) :
    Served p lib post u :=
  programSet world ⟨bad.pc, bad.tls, df, (bad.regs 4 (by decide)).trans top,
    (bad.regs 5 (by decide)).trans frame⟩ bad.mem low (by decide) h next

/-- The object of the script does not hold the result. -/
private theorem scriptResult {m heap : Memory}
    (fixed : FrameFixed p H lib S base fs programShape C.sp C.rest)
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.cells
      (scriptBlocks data cap))
    (script : HeapScript m (C.sp + 112#64) data cap bytes)
    (keep : Changes ((C.err, 4) :: spots C.sp [(56#64, 1)]) m heap) :
    HeapScript heap (C.sp + 112#64) data cap bytes := by
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have object : ∀ r ∈ (C.err, 4) :: spots C.sp [(56#64, 1)], Apart r (C.sp + 112#64, 32) :=
    List.forall_mem_cons.mpr ⟨((fixed.apart _ own).mono (programShape.slots
      (os := [(112#64, 32)]) (by decide) _ (by simp [spots]))).symm,
      List.forall_mem_singleton.mpr (SlotsApart.spots (r := (56#64, 1)) (s := (112#64, 32))
        (by decide))⟩
  refine script.after keep (.apart (r := (C.sp + 112#64, 32)) object) ?_
  rcases script.form with ⟨short, rfl, -⟩ | ⟨some, block⟩
  · exact .apart (r := (C.sp + 112#64, bytes.length)) fun r mem =>
      (object r mem).mono_right (.head (by omega))
  · refine .apart (r := (data, bytes.length)) fun r mem => ?_
    have part : Part r S := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fixed.inside _ own
      · exact fixed.stacked (os := [(56#64, 1)]) (by decide) r mem
    exact (h.away part (data, cap) (by simp [scriptBlocks_some some])).mono_right
      (.head block.fits)

/-- The result and the status are known. The script goes back to the storage
and the function returns. -/
theorem programRelease (world : ProgramSetting p H lib S base start fs C)
    (site : ProgramSite C fs (programEntry + 300) u)
    (size : u.regs 0 = word (sizeField cap bytes.length))
    (script : HeapScript u.mem (C.sp + 112#64) data cap bytes)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem
      ((56#64, 1, value) :: C.cells) (scriptBlocks data cap))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have small := script.short
  have ptr : cap ≠ 0 → readLE u.mem (C.sp + 112#64) 8 = data := fun some => by
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr
  have inline : cap = 0 → bytes.length ≤ 28 := fun none => by
    rcases script.form with ⟨short, -⟩ | ⟨some, -⟩ <;> omega
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, rest⟩ := programFree (f := f) (fs := fsV) linked fixed.room top frame size
    inline small ptr
  have dfW := path.direction.trans df
  refine .code path ?_
  by_cases none : cap = 0
  · rw [ite_eq_left none] at rest
    obtain ⟨pcW, tlsW, regsW, memW⟩ := rest
    subst none
    exact programExit world ⟨pcW, tlsW, dfW, regsW ▸ top, regsW ▸ frame⟩ (memW ▸ h)
      (memW ▸ code) next
  · rw [ite_eq_right none] at rest
    obtain ⟨call, block⟩ := rest
    have some : 28 < cap := by
      rcases script.form with ⟨-, -, zero, -⟩ | ⟨some, -⟩
      · exact absurd zero none
      · exact some
    rw [scriptBlocks_some some] at h
    have above : Clearance programShape ((56#64, 1, value) :: C.cells) := by
      simp only [Clearance, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide
    have h2 := h.call fixed above call
    refine h2.release fixed above call dfW (by decide) block fun v site keep h3 => ?_
    have kept := calleeSaved_all.mp site.kept
    refine programExit world ⟨site.pc, site.tls, site.direction, site.top, kept.2.1.trans frame⟩
      h3 ?_ next
    have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
    have stack := fixed.inside _ own
    have gap {os : List (Word × Nat)} (fit : programShape.Fits os) :
        ∀ q ∈ spots C.sp os, Apart q (C.err, 4) := fun q mem =>
      (fixed.apart _ own).mono (programShape.slots fit q mem)
    refine (keep.read (h2.work.owned ⟨S, List.mem_cons_self, stack⟩) (Clear.apart
      (r := (C.err, 4)) (List.forall_mem_cons.mpr ⟨(h2.away stack _ List.mem_cons_self).symm,
        gap (by decide)⟩))).trans (((callChanges call).read (Clear.apart (r := (C.err, 4))
          (gap (by decide)))).trans code)

/-- The size field of the script as the frame has it. -/
private theorem fieldAt {m : Memory} (script : HeapScript m (C.sp + 112#64) data cap bytes) :
    readLE m (C.sp + 140#64) 4 = word (sizeField cap bytes.length) ∧
      sizeField cap bytes.length < 2 ^ 32 := by
  have small := script.short
  constructor
  · rw [← script.field, BitVec.add_assoc]
    rfl
  · unfold sizeField
    split <;> omega

/-- A one-byte store uses only the low byte of its value. -/
private theorem storeByte {m : Memory} {a v w : Word} (same : v.truncate 8 = w.truncate 8) :
    storeLE 1 m a v = storeLE 1 m a w := by
  funext q
  simp only [storeLE]
  split
  · rename_i lt
    rw [show (q - a).toNat = 0 by omega]
    simpa using same
  · rfl

/-- ExecuteWitnessScript has returned its verdict. -/
theorem programReturn (world : ProgramSetting p H lib S base start fs C)
    (pc : u.pc = programEntry + 1003) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp + 18446744073709551600#64) (frame : u.regs 5 = C.sp + 720#64)
    (value_ : (u.regs 0).truncate 8 = value.truncate 8)
    (low : (value.truncate 8).zeroExtend 64 = value)
    (script : HeapScript u.mem (C.sp + 112#64) data cap bytes)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks data cap))
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨field, bound⟩ := fieldAt script
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, sizeT, memT⟩ := programResume (f := f) linked
    fixed.room top frame field bound
  rw [storeByte value_] at memT
  have h1 := storeResult fixed h low
  rw [← memT] at h1
  have keep : Changes (spots C.sp [(56#64, 1)]) m t.mem := by
    rw [memT]
    exact StackReads.spot .refl _ (by decide)
  have apartErr : Apart (C.sp + 56#64, 1) (C.err, 4) :=
    (fixed.apart (C.err, 4) (by simp [ProgramCall.rest])).mono (programShape.slots
      (os := [(56#64, 1)]) (by decide) _ (by simp [spots]))
  exact .code path (programRelease world ⟨pcT, tlsT, path.direction.trans df, topT, frameT⟩ sizeT
    (scriptResult fixed h script (keep.parts fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩))
    h1 ((keep.read (.single apartErr.reads)).trans code) next)

/-- The witness script has another hash. -/
theorem programMismatch (world : ProgramSetting p H lib S base start fs C)
    (site : ProgramSite C fs (programEntry + 1040) u) (error : u.regs 13 = C.err)
    (script : HeapScript u.mem (C.sp + 112#64) data cap bytes)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells
      (scriptBlocks data cap))
    (next : ∀ v, ProgramDone p H S base start fs C mine k 0 39 v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨field, bound⟩ := fieldAt script
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, sizeT, memT⟩ := digestMismatch (f := f) (fs := fsV)
    linked fixed.room frame error world.errSome world.stored field bound
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have h1 := storeResult (value := 0) fixed h (by decide)
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) (storeLE 1 m (C.sp + 56#64) 0) t.mem := by
    rw [memT]
    exact storeLE_changes
  have h2 := h1.store (rs := [(C.err, 4)]) (os := []) fixed keep (by
    simp only [List.forall_mem_singleton]
    exact ⟨(C.err, 4), List.mem_append_left _ own, .refl⟩) (by simp) (by simp) (by
      simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide)
  have first : Changes ((C.err, 4) :: spots C.sp [(56#64, 1)]) m (storeLE 1 m (C.sp + 56#64) 0) :=
    (storeLE_changes (n := 1)).parts (List.forall_mem_singleton.mpr
      ⟨_, List.mem_cons_of_mem _ (by simp [spots]), .refl⟩)
  have all := first.trans (keep.parts fun r mem => ⟨r, by
    simp [spots] at mem ⊢
    tauto, .refl⟩)
  exact .code path (programRelease world ⟨pcT, tlsT, path.direction.trans df, topT.trans top,
    frameT⟩ sizeT (scriptResult fixed h script all) h2 (by
      rw [memT]
      exact StackReads.four ..) next)

end BtcLean.Impl.ISA.X86.Witness
