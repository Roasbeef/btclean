import BtcLean.Impl.ISA.X86.FrameScript
import BtcLean.Impl.ISA.X86.WitnessInsert
import BtcLean.Impl.ISA.X86.WitnessProgramKeyCode
import BtcLean.Impl.ISA.X86.WitnessProgramRun
import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # P2WPKH in VerifyWitnessProgram on x86-64

  For a program of 20 bytes the function builds the script that pays to a
  key hash and runs it on the two witness items.

  Checked claims:
  * The local script is the one of the reference rule.
  * The result is that of the script, and any other number of items is a
    mismatch.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (EvalRuns)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError SpendError payToWitnessKeyHashScript)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k cost : Nat} {rows : List StackRow} {q back : Word}
  {items : List (List UInt8)} {u t : State} {post : State → Prop} {bytes : List UInt8}
  {b : UInt8} {result : Except ScriptError (List (List UInt8))}

/-- The variables are away from the insertions. -/
private theorem building_free : InsertClear C.building := by
  simp only [InsertClear, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- One opcode is stored in its slot and inserted into the script. -/
private theorem addOpcode {heap : Memory} (world : ProgramSetting p H lib S base start fs C)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building [])
    (path : CheckedTrace p u t) (df : u.directionFlag = false)
    (ready : InsertCall u.regs u.mem fs C.sp q back b.toBitVec bytes.length t heap)
    (user : back.toNat < 2 ^ 47) (place : q ∈ [(108 : Word), 109, 110, 111])
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 bytes) (short : bytes.length < 28)
    (next : ∀ v, CallSite C.sp fs t.regs back v →
      HeapScript v.mem (C.sp + 112#64) (C.sp + 112#64) 0 (bytes ++ [b]) →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have away : SlotsApart (q, 1) (112#64, 32) ∧ SlotsApart (18446744073709551608#64, 8) (q, 1) ∧
      programShape.Fits [(q, 1)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl | rfl | rfl <;> decide
  have gap : ∀ o ∈ [(q, 1)], ∀ z ∈ cellSlots C.building, SlotsApart o z := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    simp only [ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    rcases place with rfl | rfl | rfl | rfl <;> decide
  have h1 := (h.store (rs := []) (os := [(q, 1)]) fixed ready.keep (by simp) away.2.2 gap
    building_clear.fits).call fixed building_clear ready.call
  have script1 : HeapScript t.mem (C.sp + 112#64) (C.sp + 112#64) 0 bytes := by
    have one := SlotsApart.spots (sp := C.sp) away.1
    have two := SlotsApart.spots (sp := C.sp) (r := (18446744073709551608#64, 8))
      (s := (112#64, 32)) (by decide)
    refine (script.after ready.keep ?_ ?_).after (callChanges ready.call) ?_ ?_
    · exact .single one.reads
    · exact .single (one.mono_right (.head (by omega))).reads
    · exact .single two.reads
    · exact .single (two.mono_right (.head (by omega))).reads
  have byte : t.mem (C.sp + q) = b.toBitVec := by
    refine (callChanges ready.call _ (outside_iff.mpr fun r mem hit => ?_)).trans ready.byte
    obtain rfl := List.mem_singleton.mp mem
    exact SlotsApart.spots (sp := C.sp) away.2.1 _ hit (by simp [Hits])
  exact .code path (appendLocal h1 fixed world.linked ready.call (path.direction.trans df) user
    script1 short ready.dst ready.place ready.src byte place building_free next)

/-- The registers while the script grows. RBX has the object, R13 the
status pointer and R14 the witness items. -/
private structure KeySite (C : ProgramCall) (fs src pc : Word) (v : State) : Prop where
  site : ProgramSite C fs pc v
  object : v.regs 3 = C.sp + 112#64
  status : v.regs 13 = C.err
  items : v.regs 14 = src

/-- They survive an insertion. -/
private theorem KeySite.next {heap : Memory} {op : BitVec 8} {n : Nat} {pc : Word} {v : State}
    (at_ : KeySite C fs src pc u)
    (ready : InsertCall u.regs u.mem fs C.sp q back op n t heap) (object : t.regs 3 = C.sp + 112#64)
    (site : CallSite C.sp fs t.regs back v) : KeySite C fs src back v := by
  have kept := calleeSaved_all.mp site.kept
  have regs := ready.regs
  simp only [List.forall_mem_cons] at regs
  exact ⟨⟨site.pc, site.tls, site.direction, site.top,
    kept.2.1.trans (regs.1.trans at_.site.frame)⟩,
    kept.1.trans object, kept.2.2.2.1.trans (regs.2.1.trans at_.status),
    kept.2.2.2.2.1.trans (regs.2.2.1.trans at_.items)⟩

/-- The size field as the code reads it. -/
private theorem scriptSize {m : Memory}
    (script : HeapScript m (C.sp + 112#64) (C.sp + 112#64) 0 bytes) :
    readLE m (C.sp + 140#64) 4 = word bytes.length := by
  have field : readLE m (C.sp + 112#64 + 28#64) 4 = word bytes.length := script.field
  rwa [BitVec.add_assoc] at field

/-- The first two opcodes. -/
private theorem buildHead (world : ProgramSetting p H lib S base start fs C)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building [])
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (site : ProgramSite C fs (programEntry + 1080) u) (status : u.regs 13 = C.err)
    (items : u.regs 14 = src)
    (next : ∀ v, KeySite C fs src (programEntry + 1162) v →
      HeapScript v.mem (C.sp + 112#64) (C.sp + 112#64) 0 [0x76, 0xa9] →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcU, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pcU tls
  obtain ⟨-, t, path, heap, ready, object⟩ := keyDup (f := f) (fs := fsV) linked fixed.room top
    frame
  refine addOpcode (b := 0x76) (bytes := []) world h path df ready (by decide) (by decide) script
    (by decide) fun v site script h => ?_
  have kept := calleeSaved_all.mp site.kept
  have regs := ready.regs
  simp only [List.forall_mem_cons] at regs
  have at1 : KeySite C fsV src (programEntry + 1112) v :=
    ⟨⟨site.pc, site.tls, site.direction, site.top, kept.2.1.trans (regs.1.trans frame)⟩,
      kept.1.trans object, kept.2.2.2.1.trans (regs.2.1.trans status),
      kept.2.2.2.2.1.trans (regs.2.2.1.trans items)⟩
  have linked := world.linked.work fixed.ses h.work
  have size := scriptSize script
  have at0 := at1
  obtain ⟨pc, r, f, m, fsW⟩ := v
  obtain ⟨⟨pcU, tls, df2, top, frame⟩, object, status, items⟩ := at1
  dsimp only at *
  subst pcU tls
  obtain ⟨-, t, path, heap, ready, object⟩ := keyHash (f := f) (fs := fsW) linked fixed.room top
    frame object size (by decide)
  exact addOpcode (b := 0xa9) (bytes := [0x76]) world h path df2 ready (by decide) (by decide)
    script (by decide) fun v site script h => next v (at0.next ready object site) script h

/-- The last two opcodes. -/
private theorem buildTail (world : ProgramSetting p H lib S base start fs C)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building [])
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 bytes) (short : bytes.length < 27)
    (at0 : KeySite C fs src (programEntry + 1177) u) (result : u.regs 0 = C.sp + 112#64)
    (next : ∀ v, KeySite C fs src (programEntry + 1270) v →
      HeapScript v.mem (C.sp + 112#64) (C.sp + 112#64) 0 (bytes ++ [0x88, 0xac]) →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have size := scriptSize script
  have at1 := at0
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨⟨pcU, tls, df, top, frame⟩, object, status, items⟩ := at1
  dsimp only at *
  subst pcU tls
  obtain ⟨-, t, path, heap, ready, same, r15⟩ := keyVerify (f := f) (fs := fsV) linked fixed.room
    top frame result size (by omega)
  refine addOpcode (b := 0x88) world h path df ready (by decide) (by decide) script (by omega)
    fun v site script h => ?_
  have r15 := (calleeSaved_all.mp site.kept).2.2.2.2.2.trans r15
  have at0 := at0.next ready (same.trans object) site
  have linked := world.linked.work fixed.ses h.work
  have size := scriptSize script
  have at1 := at0
  obtain ⟨pc, r, f, m, fsW⟩ := v
  obtain ⟨⟨pcU, tls, df2, top, frame⟩, object, status, items⟩ := at1
  dsimp only at *
  subst pcU tls
  obtain ⟨-, t, path, heap, ready, same⟩ := keyCheck (f := f) (fs := fsW) linked fixed.room top
    frame r15 size (by simp; omega)
  refine addOpcode (b := 0xac) world h path df2 ready (by decide) (by decide) script
    (by simp; omega) fun v site script h => next v (at0.next ready (same.trans object) site) ?_ h
  simpa using script

/-- The four opcodes and the push make the script of the reference rule. -/
private theorem buildScript (world : ProgramSetting p H lib S base start fs C)
    (size : C.hash.length = 20)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building [])
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (site : ProgramSite C fs (programEntry + 1080) u) (status : u.regs 13 = C.err)
    (items : u.regs 14 = src)
    (next : ∀ v, KeySite C fs src (programEntry + 1270) v →
      HeapScript v.mem (C.sp + 112#64) (C.sp + 112#64) 0 (payToWitnessKeyHashScript C.hash) →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.building [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  refine buildHead world h script site status items fun v at0 script h => ?_
  have linked := world.linked.work fixed.ses h.work
  have at1 := at0
  obtain ⟨pc, r, f, m, fsV⟩ := v
  obtain ⟨⟨pcU, tls, df, top, frame⟩, object, status, items⟩ := at1
  dsimp only at *
  subst pcU tls
  obtain ⟨-, t, path, call, dst, from_⟩ := keyPush (f := f) (fs := fsV) linked fixed.room top frame
    object (h.cells (56#64, 8, C.program) List.mem_cons_self)
  have h1 := h.call fixed building_clear call
  have two := SlotsApart.spots (sp := C.sp) (r := (18446744073709551608#64, 8))
    (s := (112#64, 32)) (by decide)
  have script1 : HeapScript t.mem (C.sp + 112#64) (C.sp + 112#64) 0 [0x76, 0xa9] :=
    script.after (callChanges call) (.single two.reads)
      (.single (two.mono_right (.head (by simp))).reads)
  obtain ⟨_, trail, -⟩ := h1.trail
  have input := world.program.now trail
  refine .code path (h1.push fixed call (path.direction.trans df) (by decide) script1 (by simp)
    (input.operand List.mem_cons_self) (by simp [size]) dst from_ (by decide) (by decide)
    (by decide) ?_ building_clear.fits fun v site result script h => ?_)
  · simp only [pushSlots, ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons,
      List.map_nil]
    decide
  have kept := calleeSaved_all.mp site.kept
  refine buildTail world h script (by simp [Script.pushEncoding, size]) ⟨⟨site.pc, site.tls,
    site.direction, site.top, kept.2.1.trans frame⟩, kept.1.trans object,
    kept.2.2.2.1.trans status, kept.2.2.2.2.1.trans items⟩ result fun v at_ script h =>
      next v at_ ?_ h
  exact script

/-- The verdict for a key hash. The stack `items` has the result
`result`. -/
def keyRule (items : List (List UInt8)) (result : Except ScriptError (List (List UInt8))) :
    Except SpendError Unit :=
  if items.length = 2 then itemsRule items result else .error .witnessProgramMismatch

/-- The two items run with the script. -/
private theorem runKey (world : ProgramSetting p H lib S base start fs C)
    (size : C.hash.length = 20)
    (runs : EvalRuns p H lib S base fs C.flags C.checker 1 (payToWitnessKeyHashScript C.hash)
      items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (two : rows.length = 2)
    (h : FrameState H S base start programShape C.sp C.rest mine
      (k + cost + stackUnits rows) u.mem C.building [])
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (site : ProgramSite C fs (programEntry + 1080) u) (status : u.regs 13 = C.err)
    (items_ : u.regs 14 = src)
    (next : ∀ v, ProgramDone p H S base start fs C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  refine buildScript world size h script site status items_ fun v at_ script h => ?_
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  obtain ⟨⟨pc, tls, df, top, frame⟩, object, status, items_⟩ := at_
  dsimp only at *
  subst pc tls
  have cell {v : Word × Nat × Word} (mem : v ∈ C.cells) : readLE m (C.sp + v.1) v.2.1 = v.2.2 :=
    h.cells v (List.mem_cons_of_mem _ mem)
  obtain ⟨-, t, path, pcT, tlsT, topT, kept, r7, r6, r2, r1, r8, r9, keep, pushed⟩ := keyCall
    (f := f) (fs := fsV) linked fixed.room top frame object
    (cell (v := (40#64, 8, C.checker)) (by simp [ProgramCall.cells]))
    (cell (v := (52#64, 4, C.flags)) (by simp [ProgramCall.cells]))
  rw [status] at pushed
  have gap : ∀ o ∈ [((18446744073709551592#64 : Word), 24)], ∀ z ∈ cellSlots C.building,
      SlotsApart o z := by
    simp only [ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h1 := (h.store (rs := []) (os := [(18446744073709551592#64, 24)]) fixed keep (by simp)
    (by decide) gap building_clear.fits).forget (news := C.cells)
      fun v mem => List.mem_cons_of_mem _ mem
  have away := SlotsApart.spots (sp := C.sp) (r := (18446744073709551592#64, 24))
    (s := (112#64, 32)) (by decide)
  have length : (payToWitnessKeyHashScript C.hash).length = 25 := by
    simp [payToWitnessKeyHashScript, Script.pushEncoding, size]
  have fit : (payToWitnessKeyHashScript C.hash).length ≤ 32 := by omega
  have script1 : HeapScript t.mem (C.sp + 112#64) (C.sp + 112#64) 0
      (payToWitnessKeyHashScript C.hash) :=
    script.after keep (.single away.reads) (.single (away.mono_right (.head fit)).reads)
  refine .code path (runWitness (back := programEntry + 1315) world (fun _ => runs) input same
    (by omega) (by decide) script1
    h1 pcT tlsT (path.direction.trans df) topT (r7.trans items_)
    (by rw [two]; exact r6) r2 r1 r8 r9 (by simpa only [Cells, List.forall_mem_cons] using pushed)
    fun v site value code script h => ?_)
  have kept' := calleeSaved_all.mp site.kept
  have frame' := kept'.2.1.trans ((calleeSaved_all.mp kept).2.1.trans frame)
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  obtain ⟨pc, top, -, tls, df2⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, rfl⟩ := keyBack (r := r) (f := f) (fs := fsV) linked
  exact .code path (programReturn world rfl rfl (path.direction.trans df2) top frame' value (by
    cases itemsRule items result <;> rfl) script h code next)

/-- For a program of 20 bytes the function has the result of the reference
rule. -/
theorem programKeyHash (world : ProgramSetting p H lib S base u.mem fs C)
    (size : C.hash.length = 20)
    (runs : items.length = 2 → EvalRuns p H lib S base fs C.flags C.checker 1
      (payToWitnessKeyHashScript C.hash) items cost result)
    (input : WitnessInput p H S base vec src rows) (same : stackItems rows = items)
    (entry : ProgramEntry p H S base fs C vec mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ProgramDone p H S base u.mem fs C mine k (spendValue (keyRule items result))
      (spendStatus (keyRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have count : items.length = rows.length := by simp [← same, stackItems]
  refine programStart world input entry fun v site kind script h => ?_
  rw [ite_eq_right (by omega), ite_eq_left size] at site
  have linked := world.linked.work fixed.ses h.work
  have few := input.items.few
  generalize u.mem = start at *
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, rest⟩ := countTwo (f := f) (fs := fsV) linked fixed.room frame kind.arg
    kind.status world.errSome kind.count (by omega) world.stored
  refine .code path ?_
  by_cases two : rows.length = 2
  · rw [ite_eq_left two] at rest
    obtain ⟨pcT, tlsT, regsT, memT⟩ := rest
    rw [keyRule, ite_eq_left (count.trans two)] at next
    exact runKey world size (runs (count.trans two)) input.items same two (memT ▸ h)
      (memT ▸ script) ⟨pcT, tlsT, path.direction.trans df, regsT ▸ top, regsT ▸ frame⟩
      (regsT ▸ kind.status) (regsT ▸ kind.items) next
  · rw [ite_eq_right two] at rest
    rw [keyRule, ite_eq_right (by omega)] at next
    exact programFail world rest (path.direction.trans df) top frame (by decide)
      (FrameState.fewer (j := cost + stackUnits rows) (by rwa [← Nat.add_assoc]) |>.forget
        fun v mem => List.mem_cons_of_mem _ mem) next

end BtcLean.Impl.ISA.X86.Witness
