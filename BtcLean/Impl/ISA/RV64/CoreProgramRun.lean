import BtcLean.Impl.ISA.RV64.CoreExecuteRun
import BtcLean.Impl.ISA.RV64.CoreProgramStart

/-!
  # RV64 VerifyWitnessProgram runs ExecuteWitnessScript

  The script lies in the local object at offset 152. The callee may change
  only its own frame, the execution data and the status word.

  Checked claims:
  * `callAround`: any proof about ExecuteWitnessScript gives one about the call. The script and
    the local variables stay as they are.
  * `runWitness`: for version 0 the result and the status are those of the reference rule for
    the items.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ItemsFit itemsRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError)
open CoreEval (Regs EvalRuns)
open CoreScriptHash (VerifySite ScriptInput)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {data back src version value status : Word} {C : ProgramCall}
  {vals : List (Nat × Word)} {mine : List (Word × Nat)} {k cap cost : Nat} {code : List UInt8}
  {rows : List StackRow} {items : List (List UInt8)} {u : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The bytes of a script lie in its object or in its block. -/
private theorem script_part (script : HeapScript m (C.sp + 152#64) data cap code) :
    ∃ r ∈ (C.sp + 152#64, 32) :: scriptBlocks data cap, Part (data, code.length) r := by
  rcases script.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
  · exact ⟨_, List.mem_cons_self, .head (by omega)⟩
  · exact ⟨(data, cap), by simp [scriptBlocks_some some], .head block.fits⟩

/-- The call of ExecuteWitnessScript for the signature version `version` as its
own frame sees it. -/
def ProgramCall.execute (C : ProgramCall) (g : Nat → Word) (back data : Word)
    (code : List UInt8) (version : Word) : ExecuteCall where
  sp := C.sp + 18446744073709551440#64
  g := g
  back := back
  cell := C.cell
  guard := C.guard
  script := C.sp + 152#64
  data := data
  code := code
  flags := C.flags
  version := version
  checker := C.checker
  exec := C.sp + 552#64
  execSize := if version = 3#64 then 121 else 40
  err := C.err

/-- The callee's frame lies below the present one. -/
private theorem range_eq {g : Nat → Word} :
    executeShape.range (C.execute g back data code version).sp =
      (C.sp + 18446744073709483920#64, 67696) := by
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
def executeSlots : List (Word × Nat) := [(18446744073709483920#64, 67696), (552#64, 121)]

/-- The callee's ranges are parts of slots or the status word. -/
private theorem ranges_part {g : Nat → Word} : ∀ r ∈
    executeShape.range (C.execute g back data code version).sp ::
      (C.execute g back data code version).rest,
    ∃ q ∈ [(C.err, 4)] ++ spots C.sp executeSlots, Part r q := by
  rw [range_eq]
  simp only [ExecuteCall.rest, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  refine ⟨⟨_, by simp [executeSlots, spots], .refl⟩, ⟨_, by simp [ProgramCall.execute], .refl⟩,
    ⟨(C.sp + 552#64, 121), by simp [executeSlots, spots], Part.head (execute_le)⟩⟩

/-- The call with the state of VerifyWitnessProgram around it, for any proof
of the callee. -/
theorem callAround (world : ProgramSetting p H lib S base start C)
    (small : code.length ≤ 4000000) (even : back.toNat % 2 = 0)
    (script : HeapScript u.mem (C.sp + 152#64) data cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + stackUnits rows)
      u.mem C.cells (scriptBlocks data cap))
    (args : ExecuteArgs C src rows.length back version u) (hold : Regs vals u.regs)
    (own : ∀ v ∈ vals, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp)) (top : u.regs 2 = C.sp)
    (callee : ExecuteSetting p H lib S base u.mem (C.execute u.regs back data code version) →
      ExecuteEntry p H S base (C.execute u.regs back data code version) src rows
        (scriptBlocks data cap ++ mine) (k + cost + stackUnits rows) u →
      (∀ v, ExecuteDone p H S base u.mem (C.execute u.regs back data code version)
        (scriptBlocks data cap ++ mine) k value status v → Served p lib post v) →
      Served p lib post u)
    (next : ∀ v, VerifySite vals back v → v.regs 10 = value → readLE v.mem C.err 4 = status →
      HeapScript v.mem (C.sp + 152#64) data cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks data cap) → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have at0 : C.sp = (C.execute u.regs back data code version).sp + 176#64 := by
    rw [ProgramCall.execute, BitVec.add_assoc]
    exact (BitVec.add_zero _).symm
  have inner : StackFrame S 67520 176 (C.execute u.regs back data code version).sp :=
    fixed.frame.callee (taken := 176) at0 (by decide) (by decide) (by decide)
  have errGap {os : List (Word × Nat)} (fit : programShape.Fits os) :
      ∀ q ∈ spots C.sp os, Apart q (C.err, 4) := fun q mem =>
    (fixed.apart _ errRest).mono (programShape.slots fit q mem)
  have execPart : Part (C.sp + 552#64, (C.execute u.regs back data code version).execSize) S :=
    (Part.head (execute_le (g := u.regs))).trans
      (fixed.stacked (os := [(552#64, 121)]) (by decide) _ (by simp [spots]))
  have fixed' : ExecuteFixed p H lib S base (C.execute u.regs back data code version) := by
    refine ⟨fixed.ses, inner, executeShape_calls, ?_, ?_⟩
    · simp only [ExecuteCall.rest, ProgramCall.execute, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      exact ⟨fixed.inside _ errRest, execPart⟩
    · rw [range_eq]
      simp only [ExecuteCall.rest, ProgramCall.execute, List.forall_mem_cons, List.not_mem_nil,
        false_imp_iff, implies_true, and_true]
      exact ⟨errGap (os := [(18446744073709483920#64, 67696)]) (by decide) _ (by simp [spots]),
        (SlotsApart.spots (r := (18446744073709483920#64, 67696)) (s := (552#64, 121))
          (by decide)).mono_right (Part.head (execute_le (C := C) (back := back) (data := data)
            (code := code) (g := u.regs)))⟩
  have object : Part (C.sp + 152#64, 32) S :=
    fixed.stacked (os := [(152#64, 32)]) (by decide) _ (by simp [spots])
  have objectGap : ∀ r ∈ [(C.err, 4)] ++ spots C.sp executeSlots,
      Apart r (C.sp + 152#64, 32) := by
    simp only [List.singleton_append, List.forall_mem_cons]
    exact ⟨(errGap (os := [(152#64, 32)]) (by decide) _ (by simp [spots])).symm, fun r mem =>
      spots_apart (sp := C.sp) (zs := [(152#64, 32)]) (by decide) r mem _ (by simp [spots])⟩
  have stacked : ∀ r ∈ [(C.err, 4)] ++ spots C.sp executeSlots, Part r S := by
    simp only [List.singleton_append, List.forall_mem_cons]
    exact ⟨fixed.inside _ errRest, fixed.stacked (by decide)⟩
  obtain ⟨q, mem, part⟩ := script_part script
  have dataIn : ∃ b ∈ S :: (scriptBlocks data cap ++ mine), Part (data, code.length) b := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨S, List.mem_cons_self, part.trans object⟩
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_append_left _ mem), part⟩
  have dataOwn : H.Owned u.mem data code.length := h.work.owned (r := (data, code.length)) dataIn
  have dataGap : ∀ r ∈ [(C.err, 4)] ++ spots C.sp executeSlots, Apart r (data, code.length) := by
    intro r mem'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (objectGap r mem').mono_right part
    · exact (h.away (stacked r mem') q mem).mono_right part
  have world' : ExecuteSetting p H lib S base u.mem (C.execute u.regs back data code version) := by
    refine ⟨fixed', world.linked, world.interpreter, world.guard, even, world.errSome,
      world.errEven, fixed.room.even 552#64 8 (by decide), world.plain, ?_, world.third, world.span,
      world.most, fun other => ite_eq_right other⟩
    exact ⟨⟨script.storage, fixed.room.even 152#64 8 (by decide),
      (fixed.ses.stack object).1, fixed.ses.readable h.work dataIn, script.bytes, small⟩,
      h.work.owned ⟨S, List.mem_cons_self, object⟩, dataOwn,
      fun r mem => by
        obtain ⟨q, own, part⟩ := ranges_part r mem
        exact (objectGap q own).mono part, fun r mem => by
        obtain ⟨q, own, part⟩ := ranges_part r mem
        exact (dataGap q own).mono part⟩
  have entry : ExecuteEntry p H S base (C.execute u.regs back data code version) src rows
      (scriptBlocks data cap ++ mine) (k + cost + stackUnits rows) u :=
    ⟨args.pc, args.link, top.trans at0, fun _ _ => rfl, args.items, args.count, args.script,
      args.flags, args.version, args.checker, args.exec, args.err, h.work⟩
  refine callee world' entry fun v done => ?_
  obtain ⟨site, value, status, work, news, trail⟩ := done
  have trail := trail.parts ranges_part
  have gap : ∀ o ∈ executeSlots, ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
    simp only [executeSlots, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h1 := h.callee (rs := [(C.err, 4)]) (os := executeSlots) fixed trail work
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_left _ errRest, .refl⟩) (by decide) gap
    program_clear.fits
  have script1 : HeapScript v.mem (C.sp + 152#64) data cap code :=
    script.keeps trail.keeps (h.work.owned ⟨S, List.mem_cons_self, object⟩) dataOwn
      (Clear.apart (r := (C.sp + 152#64, 32)) objectGap)
      (Clear.apart (r := (data, code.length)) dataGap)
  rw [← at0] at site
  exact next v ⟨site.pc, returnRegs hold site own⟩ value status script1 h1

/-- The call for version 0 with the state of VerifyWitnessProgram around it. -/
theorem runWitness (world : ProgramSetting p H lib S base start C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base C.cell C.flags C.checker 1 code items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (small : code.length ≤ 4000000) (even : back.toNat % 2 = 0)
    (script : HeapScript u.mem (C.sp + 152#64) data cap code)
    (h : FrameState H S base start programShape C.sp C.rest mine (k + cost + stackUnits rows)
      u.mem C.cells (scriptBlocks data cap))
    (args : ExecuteArgs C src rows.length back 1 u) (hold : Regs vals u.regs)
    (own : ∀ v ∈ vals, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp)) (top : u.regs 2 = C.sp)
    (next : ∀ v, VerifySite vals back v →
      v.regs 10 = spendValue (itemsRule items result) →
      readLE v.mem C.err 4 = spendStatus (itemsRule items result) →
      HeapScript v.mem (C.sp + 152#64) data cap code →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells
        (scriptBlocks data cap) → Served p lib post v) :
    Served p lib post u :=
  callAround (version := 1) world small even script h args hold own top
    (fun world' entry next => executeScript world' runs (.inr rfl) input same entry next) next

end BtcLean.Impl.ISA.RV64.CoreWitness
