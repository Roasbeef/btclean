import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.X86.WitnessProgramExit
import BtcLean.Impl.ISA.X86.WitnessScriptRun

/-!
  # The call of ExecuteWitnessScript on x86-64

  Both kinds of version 0 spends end with this call. The script is the
  local object at offset 112 and the execution data is at offset 528.

  Checked claims:
  * The call has the result of the reference rule for the given items.
  * The script object and the local variables stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ItemsFit)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (EvalRuns)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus ScriptAt ScriptInput)
open BtcLean.Script (ScriptError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs data back src version value status : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {code : List UInt8} {rows : List StackRow}
  {items : List (List UInt8)} {u : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The bytes of a script lie in its object or in its block. -/
private theorem script_part (script : HeapScript m (C.sp + 112#64) data cap code) :
    ∃ r ∈ (C.sp + 112#64, 32) :: scriptBlocks data cap, Part (data, code.length) r := by
  rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact ⟨_, List.mem_cons_self, .head (by omega)⟩
  · exact ⟨(data, cap), by simp [scriptBlocks_some some], .head block.fits⟩

/-- The call of ExecuteWitnessScript as its own frame sees it. -/
def ProgramCall.execute (C : ProgramCall) (g : Nat → Word) (back data : Word)
    (code : List UInt8) (version : Word) : ExecuteCall where
  sp := C.sp + 18446744073709551440#64
  g := g
  back := back
  guard := C.guard
  script := C.sp + 112#64
  data := data
  code := code
  flags := C.flags
  version := version
  checker := C.checker
  exec := C.sp + 528#64
  execSize := if version = 3#64 then 121 else 40
  err := C.err

/-- The callee's frame lies below the present one. -/
private theorem range_eq {g : Nat → Word} :
    executeShape.range (C.execute g back data code version).sp =
      (C.sp + 18446744073709483808#64, 67808) := by
  rw [FrameShape.range, ProgramCall.execute, executeShape, BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  rfl

/-- No version changes more than 121 bytes of the execution data. -/
private theorem execute_le {g : Nat → Word} :
    (C.execute g back data code version).execSize ≤ 121 := by
  change (if version = 3#64 then 121 else 40) ≤ 121
  split <;> decide

/-- The slots that the callee may change. A tapscript may change 121 bytes
of the execution data, the other versions 40. -/
def executeSlots : List (Word × Nat) := [(18446744073709483808#64, 67808), (528#64, 121)]

/-- The callee's ranges are parts of slots or the status word. -/
private theorem ranges_part {g : Nat → Word} : ∀ r ∈
    executeShape.range (C.execute g back data code version).sp ::
      (C.execute g back data code version).rest,
    ∃ q ∈ [(C.err, 4)] ++ spots C.sp executeSlots, Part r q := by
  rw [range_eq]
  simp only [ExecuteCall.rest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  refine ⟨⟨_, by simp [executeSlots, spots], .refl⟩, ⟨_, by simp [ProgramCall.execute], .refl⟩,
    ⟨(C.sp + 528#64, 121), by simp [executeSlots, spots], Part.head (execute_le)⟩⟩

/-- The call with the state of VerifyWitnessProgram around it, for any proof
of the callee. -/
theorem callAround (world : ProgramSetting p H lib S base start fs C)
    (small : code.length ≤ 4000000) (user : back.toNat < 2 ^ 47)
    (script : HeapScript u.mem (C.sp + 112#64) data cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + stackUnits rows)
      u.mem C.cells (scriptBlocks data cap))
    (pc : u.pc = executeEntry) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp + 18446744073709551592#64) (itemsArg : u.regs 7 = src)
    (countArg : u.regs 6 = word rows.length) (scriptArg : u.regs 2 = C.sp + 112#64)
    (flagsArg : u.regs 1 = (C.flags.truncate 32).zeroExtend 64) (versionArg : u.regs 8 = version)
    (versionWord : (version.truncate 32).zeroExtend 64 = version)
    (checkerArg : u.regs 9 = C.checker)
    (pushed : Cells u.mem C.sp [(18446744073709551592#64, 8, back),
      (18446744073709551600#64, 8, C.sp + 528#64), (18446744073709551608#64, 8, C.err)])
    (callee : ExecuteSetting p H lib S base u.mem fs (C.execute u.regs back data code version) →
      ExecuteEntry p H S base fs (C.execute u.regs back data code version) src rows
        (scriptBlocks data cap ++ mine) (k + cost + stackUnits rows) u →
      (∀ v, ExecuteDone p H S base u.mem fs (C.execute u.regs back data code version)
        (scriptBlocks data cap ++ mine) k value status v → Served p lib post v) →
      Served p lib post u)
    (next : ∀ v, CallSite (C.sp + 18446744073709551600#64) fs u.regs back v →
      (v.regs 0).truncate 8 = value.truncate 8 → readLE v.mem C.err 4 = status →
      HeapScript v.mem (C.sp + 112#64) data cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks data cap) → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have at0 : C.sp = (C.execute u.regs back data code version).sp + 176#64 := by
    rw [ProgramCall.execute, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have inner : StackFrame S 67632 176 (C.execute u.regs back data code version).sp :=
    fixed.frame.callee (taken := 176) at0 (by decide) (by decide) (by decide)
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have errGap {os : List (Word × Nat)} (fit : programShape.Fits os) :
      ∀ q ∈ spots C.sp os, Apart q (C.err, 4) := fun q mem =>
    (fixed.apart _ own).mono (programShape.slots fit q mem)
  have execPart : Part (C.sp + 528#64, (C.execute u.regs back data code version).execSize) S :=
    (Part.head (execute_le (g := u.regs))).trans
      (fixed.stacked (os := [(528#64, 121)]) (by decide) _ (by simp [spots]))
  have fixed' : ExecuteFixed p H lib S base fs (C.execute u.regs back data code version) := by
    refine ⟨fixed.ses, inner, executeShape_usable, ?_, ?_⟩
    · simp only [ExecuteCall.rest, ProgramCall.execute, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      exact ⟨fixed.inside _ own, execPart⟩
    · rw [range_eq]
      simp only [ExecuteCall.rest, ProgramCall.execute, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      exact ⟨errGap (os := [(18446744073709483808#64, 67808)]) (by decide) _ (by simp [spots]),
        (SlotsApart.spots (r := (18446744073709483808#64, 67808)) (s := (528#64, 121))
          (by decide)).mono_right (Part.head (execute_le (C := C) (back := back) (data := data)
            (code := code) (g := u.regs)))⟩
  have object : Part (C.sp + 112#64, 32) S :=
    fixed.stacked (os := [(112#64, 32)]) (by decide) _ (by simp [spots])
  have objectGap : ∀ r ∈ [(C.err, 4)] ++ spots C.sp executeSlots,
      Apart r (C.sp + 112#64, 32) := by
    simp only [List.singleton_append, List.forall_mem_cons]
    exact ⟨(errGap (os := [(112#64, 32)]) (by decide) _ (by simp [spots])).symm, fun r mem =>
      spots_apart (sp := C.sp) (zs := [(112#64, 32)]) (by decide) r mem _ (by simp [spots])⟩
  have stacked : ∀ r ∈ [(C.err, 4)] ++ spots C.sp executeSlots, Part r S := by
    simp only [List.singleton_append, List.forall_mem_cons]
    exact ⟨fixed.inside _ own, fixed.stacked (by decide)⟩
  obtain ⟨q, mem, part⟩ := script_part script
  have dataOwn : H.Owned u.mem data code.length := by
    refine h.work.owned (r := (data, code.length)) ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, List.mem_cons_self, part.trans object⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
  have dataGap : ∀ r ∈ [(C.err, 4)] ++ spots C.sp executeSlots, Apart r (data, code.length) := by
    intro r mem'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (objectGap r mem').mono_right part
    · exact (h.away (stacked r mem') q mem).mono_right part
  have dataRead : UserSpan p.readable data code.length := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact span_part fixed.ses.read (part.trans object) (by dsimp only; omega)
    · have use := (h.work.usable q (List.mem_append_left _ mem)).1
      exact span_part (S := q) ⟨use.1, fun i lt => ⟨(use.2 i lt).1, (use.2 i lt).2.1⟩⟩ part
        (by dsimp only; omega)
  have world' :
      ExecuteSetting p H lib S base u.mem fs (C.execute u.regs back data code version) := by
    refine ⟨fixed', world.linked, world.interpreter, world.guard, user, world.errSome,
      world.flagsWord, versionWord, world.plain, ?_, fun other => ite_eq_right other⟩
    exact ⟨⟨script.storage, span_part fixed.ses.read object (by norm_num), dataRead,
      script.bytes, small⟩, h.work.owned ⟨S, List.mem_cons_self, object⟩, dataOwn,
      fun r mem => by
        obtain ⟨q, own, part⟩ := ranges_part r mem
        exact (objectGap q own).mono part, fun r mem => by
        obtain ⟨q, own, part⟩ := ranges_part r mem
        exact (dataGap q own).mono part⟩
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at pushed
  have entry : ExecuteEntry p H S base fs (C.execute u.regs back data code version) src rows
      (scriptBlocks data cap ++ mine) (k + cost + stackUnits rows) u := by
    refine ⟨pc, ?_, tls, df, fun _ _ => rfl, ?_, itemsArg, countArg, scriptArg, ?_, ?_, checkerArg,
      ?_, ?_, h.work⟩
    · rw [top, ProgramCall.execute, BitVec.add_assoc]
      rfl
    · rw [ProgramCall.execute, BitVec.add_assoc]
      exact pushed.1
    · rw [flagsArg, world.flagsWord]
      exact world.flagsWord
    · rw [versionArg]
      exact versionWord
    · rw [ProgramCall.execute, BitVec.add_assoc]
      exact pushed.2.1
    · rw [ProgramCall.execute, BitVec.add_assoc]
      exact pushed.2.2
  refine callee world' entry fun v done => ?_
  obtain ⟨site, value, status, work, news, trail⟩ := done
  have trail := trail.parts ranges_part
  have gap : ∀ o ∈ executeSlots, ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
    simp only [executeSlots, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h1 := h.callee (rs := [(C.err, 4)]) (os := executeSlots) fixed trail work
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_left _ own, .refl⟩) (by decide) gap
    cells_fit
  have script1 : HeapScript v.mem (C.sp + 112#64) data cap code :=
    script.keeps trail.keeps (h.work.owned ⟨S, List.mem_cons_self, object⟩) dataOwn
      (Clear.apart (r := (C.sp + 112#64, 32)) objectGap)
      (Clear.apart (r := (data, code.length)) dataGap)
  refine next v ?_ value status script1 h1
  have back0 : (C.execute u.regs back data code version).sp + 160#64 =
      C.sp + 18446744073709551600#64 := by
    rw [ProgramCall.execute, BitVec.add_assoc]
    rfl
  exact back0 ▸ site

/-- The call with the state of VerifyWitnessProgram around it. -/
theorem runWitness (world : ProgramSetting p H lib S base start fs C)
    (runs : ItemsFit items → EvalRuns p H lib S base fs C.flags C.checker 1 code items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (small : code.length ≤ 4000000) (user : back.toNat < 2 ^ 47)
    (script : HeapScript u.mem (C.sp + 112#64) data cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + stackUnits rows)
      u.mem C.cells (scriptBlocks data cap))
    (pc : u.pc = executeEntry) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp + 18446744073709551592#64) (itemsArg : u.regs 7 = src)
    (countArg : u.regs 6 = word rows.length) (scriptArg : u.regs 2 = C.sp + 112#64)
    (flagsArg : u.regs 1 = (C.flags.truncate 32).zeroExtend 64) (versionArg : u.regs 8 = 1)
    (checkerArg : u.regs 9 = C.checker)
    (pushed : Cells u.mem C.sp [(18446744073709551592#64, 8, back),
      (18446744073709551600#64, 8, C.sp + 528#64), (18446744073709551608#64, 8, C.err)])
    (next : ∀ v, CallSite (C.sp + 18446744073709551600#64) fs u.regs back v →
      (v.regs 0).truncate 8 = (spendValue (itemsRule items result)).truncate 8 →
      readLE v.mem C.err 4 = spendStatus (itemsRule items result) →
      HeapScript v.mem (C.sp + 112#64) data cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks data cap) → Served p lib post v) :
    Served p lib post u := by
  exact callAround (version := 1) world small user script h pc tls df top itemsArg countArg
    scriptArg flagsArg versionArg (by decide) checkerArg pushed
    (fun world' entry next => executeScript world' runs rfl input same entry next) next

end BtcLean.Impl.ISA.X86.Witness
