import BtcLean.Impl.ISA.RV64.CoreFrameScript
import BtcLean.Impl.ISA.RV64.CoreProgramKeyCode
import BtcLean.Impl.ISA.RV64.CoreProgramRun
import BtcLean.Impl.ISA.RV64.CoreWitnessInsert

/-!
  # VerifyWitnessProgram for a key hash on RV64

  For a program of 20 bytes Core builds the script of a payment to the key
  hash and runs it with the two witness items.

  Checked claims:
  * The local script is the one of the reference rule.
  * A witness with another number of items is an error.
  * The return value and the status are those of the reference rule.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (itemsRule keyRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError payToWitnessKeyHashScript)
open CoreEval (Regs EvalRuns)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked keyRule
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {vec src q back : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k cost n : Nat} {rows : List StackRow} {vals : List (Nat × Word)}
  {items : List (List UInt8)} {u t : State} {post : State → Prop} {bytes : List UInt8}
  {b : UInt8} {result : Except ScriptError (List (List UInt8))}

/-- The variables are away from the insertions. -/
private theorem cells_free : InsertClear C.cells := by
  simp only [InsertClear, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- One opcode is stored in its slot and inserted into the script. -/
private theorem addOpcode (world : ProgramSetting p H lib S base start C)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells [])
    (path : CheckedTrace p u t) (ready : InsertCall C vals u.mem q back b.toBitVec bytes.length t)
    (own : ∀ v ∈ vals, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp)) (top : (2, C.sp) ∈ vals)
    (even : back.toNat % 2 = 0) (place : q ∈ [(52 : Word), 53, 54, 55])
    (script : HeapScript u.mem (C.sp + 152#64) (C.sp + 152#64) 0 bytes) (short : bytes.length < 28)
    (next : ∀ v, VerifySite vals back v →
      HeapScript v.mem (C.sp + 152#64) (C.sp + 152#64) 0 (bytes ++ [b]) →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells [] →
      Served p lib post v) :
    Served p lib post u := by
  have away : SlotsApart (q, 1) (152#64, 32) ∧ programShape.Fits [(q, 1)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl | rfl <;> decide
  have gap : ∀ o ∈ [(q, 1)], ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    rcases place with rfl | rfl | rfl | rfl <;> decide
  have h1 := h.store (rs := []) (os := [(q, 1)]) world.fixed ready.keep (by simp) away.2 gap
    program_clear.fits
  have one := SlotsApart.spots (sp := C.sp) away.1
  have script1 : HeapScript t.mem (C.sp + 152#64) (C.sp + 152#64) 0 bytes :=
    script.after ready.keep (.single one.reads)
      (.single (one.mono_right (.head (by omega))).reads)
  exact .code path (appendLocal h1 world.fixed world.linked
    ⟨ready.pc, rfl, ready.link, ready.regs _ top, fun _ _ => rfl⟩ even script1 short ready.dst
    ready.place ready.from_ ready.byte place cells_free fun v site =>
      next v ⟨site.pc, returnRegs ready.regs site own⟩)

/-- The size field as the code reads it. -/
private theorem scriptSize (script : HeapScript m (C.sp + 152#64) (C.sp + 152#64) 0 bytes) :
    readLE m (C.sp + 180#64) 4 = word bytes.length := by
  have field : readLE m (C.sp + 152#64 + 28#64) 4 = word bytes.length := script.field
  rwa [BitVec.add_assoc] at field

/-- The first two opcodes. -/
private theorem buildHead (world : ProgramSetting p H lib S base start C)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells [])
    (script : HeapScript u.mem (C.sp + 152#64) (C.sp + 152#64) 0 [])
    (site : VerifySite (C.main src n) (programEntry + 678) u)
    (next : ∀ v, VerifySite (C.making src) (programEntry + 734) v →
      HeapScript v.mem (C.sp + 152#64) (C.sp + 152#64) 0 [0x76, 0xa9] →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, ready⟩ := keyDup linked fixed.room regs
  refine addOpcode (b := 0x76) (bytes := []) world h path ready makingOwn
    (by simp [ProgramCall.making, ProgramCall.ground, ProgramCall.live]) (by decide) (by decide)
    script (by decide) fun v site script h => ?_
  have linked := world.linked.work fixed.ses h.work
  have size := scriptSize script
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, ready⟩ := keyHash linked fixed.room regs size (by decide)
  exact addOpcode (b := 0xa9) (bytes := [0x76]) world h path ready makingOwn
    (by simp [ProgramCall.making, ProgramCall.ground, ProgramCall.live]) (by decide) (by decide)
    script (by decide) next

/-- The last two opcodes. -/
private theorem buildTail (world : ProgramSetting p H lib S base start C)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells [])
    (script : HeapScript u.mem (C.sp + 152#64) (C.sp + 152#64) 0 bytes) (short : bytes.length < 27)
    (site : VerifySite (C.making src) (programEntry + 746) u) (made : u.regs 10 = C.sp + 152#64)
    (next : ∀ v, VerifySite (C.making src) (programEntry + 816) v →
      HeapScript v.mem (C.sp + 152#64) (C.sp + 152#64) 0 (bytes ++ [0x88, 0xac]) →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have size := scriptSize script
  have top : (2, C.sp) ∈ C.pushed src := by
    simp [ProgramCall.pushed, ProgramCall.making, ProgramCall.ground, ProgramCall.live]
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, ready⟩ := keyVerify linked fixed.room regs made size (by omega)
  refine addOpcode (b := 0x88) world h path ready pushedOwn top (by decide) (by decide) script
    (by omega) fun v site script h => ?_
  have linked := world.linked.work fixed.ses h.work
  have size := scriptSize script
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, ready⟩ := keyCheck linked fixed.room regs size (by simp; omega)
  refine addOpcode (b := 0xac) world h path ready pushedOwn top (by decide) (by decide) script
    (by simp; omega) fun v site script h => next v ⟨site.pc, headRegs site.regs⟩ ?_ h
  simpa using script

/-- The four opcodes and the push make the script of the reference rule. -/
private theorem buildScript (world : ProgramSetting p H lib S base start C)
    (size : C.hash.length = 20)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells [])
    (script : HeapScript u.mem (C.sp + 152#64) (C.sp + 152#64) 0 [])
    (site : VerifySite (C.main src n) (programEntry + 678) u)
    (next : ∀ v, VerifySite (C.making src) (programEntry + 816) v →
      HeapScript v.mem (C.sp + 152#64) (C.sp + 152#64) 0 (payToWitnessKeyHashScript C.hash) →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.cells [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  refine buildHead world h script site fun v site script h => ?_
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, link, dst, from_, regs, same⟩ := keyPush linked regs
  rw [← same] at h script
  obtain ⟨_, trail, -⟩ := h.trail
  have input := world.program.now trail
  refine .code path (h.push fixed ⟨pcT, rfl, link, (groundRegs (headRegs regs)).1,
    fun _ _ => rfl⟩ (by decide) (fixed.room.even 152#64 8 (by decide)) script (by simp)
    (input.operand List.mem_cons_self) (by simp [size]) dst from_ (by decide) (by decide)
    (by decide) ?_ program_clear.fits fun v site made script h => ?_)
  · simp only [pushSlots, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  refine buildTail world h script (by simp [Script.pushEncoding, size])
    ⟨site.pc, returnRegs regs site makingOwn⟩ made fun v site script h => next v site ?_ h
  exact script

/-- The two items run with the script. -/
private theorem runKey (world : ProgramSetting p H lib S base start C)
    (size : C.hash.length = 20)
    (runs : EvalRuns p H lib S base C.cell C.flags C.checker 1 (payToWitnessKeyHashScript C.hash)
      items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (two : rows.length = 2)
    (h : FrameState H S base start programShape C.sp C.rest mine
      (k + cost + stackUnits rows) u.mem C.cells [])
    (script : HeapScript u.mem (C.sp + 152#64) (C.sp + 152#64) 0 [])
    (site : VerifySite (C.main src n) (programEntry + 678) u)
    (next : ∀ v, ProgramDone p H S base start C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  refine buildScript world size h script site fun v site script h => ?_
  have linked := world.linked.work fixed.ses h.work
  have checker : readLE v.mem (C.sp + 8#64) 8 = C.checker := h.cells _ List.mem_cons_self
  have length : (payToWitnessKeyHashScript C.hash).length = 25 := by
    simp [payToWitnessKeyHashScript, Script.pushEncoding, size]
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, args, regs, same'⟩ := keyCall linked fixed.room regs checker
  rw [← same'] at h script
  refine .code path (runWitness world (fun _ => runs) input same (by omega) (by decide) script
    h (two.symm ▸ args) regs
    (fun v mem => makingOwn v (List.mem_append_left _ mem)) (groundRegs regs).1
    fun v site value code script h => ?_)
  exact programReturn world site.pc (headRegs site.regs) value script (by omega) h code next

/-- For a program of 20 bytes the function has the result of the reference
rule. -/
theorem programKeyHash (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (size : C.hash.length = 20)
    (runs : items.length = 2 → EvalRuns p H lib S base C.cell C.flags C.checker 1
      (payToWitnessKeyHashScript C.hash) items cost result)
    (input : WitnessInput p H S base vec src rows) (same : stackItems rows = items)
    (entry : ProgramEntry p H S base C vec mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ProgramDone p H S base u.mem C mine k (spendValue (keyRule items result))
      (spendStatus (keyRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have count : items.length = rows.length := by simp [← same, stackItems]
  refine programStart world cover input entry fun v site script h => ?_
  rw [ite_eq_right (by omega), ite_eq_left size] at site
  have linked := world.linked.work fixed.ses h.work
  have few := input.items.few
  generalize u.mem = start at *
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, rest⟩ := countTwo linked regs few world.errSome world.stored
  refine .code path ?_
  by_cases two : rows.length = 2
  · rw [ite_eq_left two] at rest
    obtain ⟨pcT, regsT, memT⟩ := rest
    rw [keyRule, ite_eq_left (count.trans two)] at next
    exact runKey world size (runs (count.trans two)) input.items same two (memT ▸ h)
      (memT ▸ script) ⟨pcT, regsT⟩ next
  · rw [ite_eq_right two] at rest
    obtain ⟨pcT, regsT, memT⟩ := rest
    rw [keyRule, ite_eq_right (by omega)] at next
    exact programSet world ⟨pcT, regsT⟩ memT (by decide)
      (FrameState.fewer (j := cost + stackUnits rows) (by rwa [← Nat.add_assoc])) next

end BtcLean.Impl.ISA.RV64.CoreWitness
