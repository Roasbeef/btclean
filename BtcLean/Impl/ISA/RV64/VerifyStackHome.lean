import BtcLean.Impl.ISA.RV64.VerifyStackLeaving
import BtcLean.Impl.ISA.RV64.VerifyBackupResultReturned
import BtcLean.Impl.ISA.RV64.VerifyBackupResultTrue

/-!
  # VerifyScript after a locking script that ends with one item

  The locking interpreter has returned successfully with one item on the
  stack. The verifier tests the item, tests the locking script against the
  templates, stores its status, releases both stacks and returns.

  Checked claims:
  * An empty item returns failure with error two.
  * The byte one returns success unless an unexpected witness is present.
  * The locking script may be any script that matches no template.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open StackItems
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (readable writable live kept releases executable imageIndex)
open Flagged (registers resultSlot resultMasks)
open KeyHash (ScriptImage)

set_option maxRecDepth 65536

variable {m heap : Memory} {out t : State} {flags : Flags} {items : Items} {ok empty : Bool}
  {script : List UInt8} {array ptr : Word} {capacity : Nat} {verdict code : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The verifier's state after the second interpreter call. -/
structure Home (flags : Flags) (script : List UInt8) (items : Items) (empty : Bool)
    (out : State) : Prop where
  /-- Control is at the instruction after the call. -/
  pc : out.pc = coreRV64VerifyScriptBase + 328
  /-- The frame, the guard and the release routine are available. -/
  env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
    (registers flags) out.mem
  /-- The verifier's registers hold their values. -/
  regs : Live (registers flags) sp 0x6028 out.regs
  /-- The verifier still holds the selected witness pointer. -/
  source : out.regs 18 = 0x4900
  /-- All linked programs and constants are loaded. -/
  image : ScriptImage script out.mem
  /-- The guard's address is intact. -/
  cell : readLE out.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028
  /-- The spilled P2SH bit is intact. -/
  bit : readLE out.mem (sp + 8) 8 = if flags.p2sh then 1 else 0
  /-- The saved stack is intact. -/
  copy : SavedCopy flags out.mem items
  /-- The witness vector is intact. -/
  view : WitnessView permissions out.mem 0x4900 empty

/-- The verifier's return to its own caller. -/
def Finished (flags : Flags) (items : Items) (array : Word) (capacity : Nat) (last : Items)
    (verdict code : Word) (out result : State) : Prop :=
  ∃ start main back,
    CheckedTrace permissions out start ∧ start.pc = coreRV64VerifyScriptBase + 380 ∧
    CopyDropped flags items start main ∧
    StackDeleted permissions live respond coreRV64VerifyScriptBase sp array capacity
      last main back ∧
    Returns permissions back (· = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = verdict ∧ (readLE result.mem 0x4000 4).truncate 32 = code.truncate 32 ∧
    Tokenizer.Keeps live main.mem result.mem

/-- The linked truth test is loaded and executable. -/
theorem Home.truth (h : Home flags script items empty out) (small : script.length ≤ 10000) :
    Text.Mapped coreRV64VerifyScriptBase truthCode out.mem ∧
    TextAccess permissions coreRV64VerifyScriptBase truthCode.size := by
  have mapped := h.image.mapped small (imageIndex coreRV64VerifyScriptBase) rfl
    (by decide +kernel)
  have ex := executable .verify (by decide +kernel)
  have truth := region_mapped mapped 0 876
  have read := region_span ex.2 (show 0 + 876 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at truth read
  exact ⟨truth, ex.1, read⟩

/-- The linked template tests, the guard and the witness are available. -/
theorem Home.templates (h : Home flags script items empty out) (small : script.length ≤ 10000)
    (other : Nonmatching permissions out.mem 0x3000
      (Slots (templateLow sp) sp (fun _ _ => True))) :
    TemplateEnv permissions out.mem coreRV64VerifyScriptBase sp (templateLow sp)
      0x6028 0x4900 (registers flags) flags.witness empty := by
  have mapped := h.image.mapped small (imageIndex coreRV64VerifyScriptBase) rfl
    (by decide +kernel)
  have ex := executable .verify (by decide +kernel)
  have code := region_mapped mapped 0 1116
  have body := region_span ex.2 (show 0 + 1116 ≤ coreRV64VerifyScript.size by decide +kernel)
  rw [BitVec.add_zero] at code body
  have loc : registers flags 11 = 0x3000 := rfl
  refine ⟨⟨code, ⟨ex.1, body⟩, away (by decide +kernel)⟩,
    ⟨h.image.mapped small (imageIndex coreRV64IsPayToScriptHashBase) rfl (by decide +kernel),
      executable .hash (by decide +kernel), away (by decide +kernel)⟩,
    ⟨h.image.mapped small (imageIndex coreRV64IsWitnessProgramBase) rfl (by decide +kernel),
      executable .witness (by decide +kernel), away (by decide +kernel)⟩,
    by decide, by decide,
    ⟨readable (by decide), writable (by decide) (by decide)⟩,
    ⟨readable (by decide), writable (by decide) (by decide)⟩,
    ⟨⟨by decide, readable (by decide)⟩, away (by decide), h.cell⟩,
    ⟨⟨by decide, readable (by decide)⟩, away (by decide)⟩, ?_,
    fun _ => ⟨away (by decide), h.view⟩⟩
  rw [loc]
  exact ⟨⟨by decide, readable (by decide)⟩, away (by decide), other⟩

omit supplied in
/-- The main destructor releases every item and the array and returns. -/
theorem leaveMain {s : State}
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem)
    (entry : MainEntry coreRV64VerifyScriptBase s)
    (leave : Leaving (registers flags) sp 0x6028 verdict s.regs)
    (stack : MainStack permissions live s.mem sp array capacity items) :
    ∃ back, StackDeleted permissions live respond coreRV64VerifyScriptBase sp array capacity
        items s back ∧
      Returns permissions back (fun t => t.pc = registers flags 1 ∧
        GetOp.Restored (registers flags) t.regs ∧ t.regs 10 = verdict ∧
        Tokenizer.Keeps live s.mem t.mem) := by
  obtain _ | ⟨⟨ptr, bytes⟩, rest⟩ := items
  · exact (stack.nonempty rfl).elim
  have room := stack.slots
  have fit := room.2.2.2.1
  have fits := stack.fits
  rw [List.length_cons] at fits
  have align : array.toNat % 8 = 0 := by have := room.2.2.1; omega
  have bound : 0 + 24 * (rest.length + 1) ≤ 24 * capacity := by omega
  have pending : Pending permissions (withRegion live array (24 * capacity)) s.mem array
      ((ptr, bytes) :: rest) :=
    ⟨stack.owned.extended room, stack.entries, align, by simp; omega,
      by simpa using room.1.2.1.field 0 _ bound,
      by simpa using (regionSpan live fit.le).field 0 _ bound⟩
  have head := stack.header
  have cap := head.2.2
  rw [BitVec.add_assoc] at cap
  exact pending.finish env ⟨head.1, cap⟩ (restrictFresh room (fun _ hx => .inl hx))
    (pending.firstFrom env entry leave head pending.access.2.2) (releases _ _ _ _)

/-- An empty item returns failure with error two. -/
theorem Home.finishFalse (h : Home flags script items empty out) (yes : out.regs 10 = 1)
    (small : script.length ≤ 10000) (sized : Sized items) (nonempty : items ≠ [])
    (limit : items.length ≤ 1000)
    (stack : Output.Header out.mem (sp + 56) array (array + 24) (array + word (24 * capacity)))
    (item : Output.Header out.mem array 0 0 0) (room : 0 < capacity)
    (slots : Heap.Fresh live permissions.readable permissions.writable 0 0 array
      (24 * capacity)) :
    ∃ result, Finished flags items array capacity [] 0 2 out result := by
  obtain ⟨truth, test⟩ := h.truth small
  have zero : ScriptRange out.mem 0 0 [] := ⟨rfl, by decide, by simp⟩
  have safe : Span permissions.readable 0 ([] : List UInt8).length := readable (by decide)
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have wide := slots.2.2.2.1
  have first : DataAccess permissions.readable array 8 :=
    ⟨align, by simpa using slots.1.2.1.field 0 8 (by omega)⟩
  have second : DataAccess permissions.readable (array + 8) 8 := by
    refine ⟨?_, slots.1.2.1.field 8 8 (by omega)⟩
    rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]
    omega
  have low : array + 24 + -24 = array := by
    rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 from rfl, BitVec.add_zero]
  have high : array + 24 + -16 = array + 8 := by
    rw [BitVec.add_assoc, show (24 : Word) + -16 = 8 from rfl]
  have more : array ≠ array + 24 := by simp
  obtain ⟨a, steps, loc, mem, args, _⟩ :=
    Verify.topItem truth (readable (by decide)) (by decide) h.regs yes
      stack.1 stack.2.1 more (low.symm ▸ first) (high.symm ▸ second)
      (low.symm ▸ item.1) (high.symm ▸ item.2.1) zero safe test
  rw [← h.pc] at steps
  change a.pc = coreRV64VerifyScriptBase + 362 at loc
  obtain ⟨from', last, cap⟩ := h.copy.bounds
  obtain ⟨start, path, dest, ready, written⟩ :=
    Verify.rejectItemWith h.env.code.1 h.env.frame.1 (by decide) args from' last cap
      (fun nz => (resultSlot flags nz).1) h.env.code.2.1
  rw [← loc, ← mem] at path
  have trace : CheckedTrace permissions out start := steps.trans path
  change start.mem = storeLE 4 out.mem 0x4000 2 at written
  have env := h.env.reported (code := 2) (resultSlot flags)
  have copy := h.copy.reported sized limit 2
  change Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
    (registers flags) (storeLE 4 out.mem 0x4000 2) at env
  change SavedCopy flags (storeLE 4 out.mem 0x4000 2) items at copy
  rw [← written] at env copy
  obtain ⟨main, saved, pc, leave, same⟩ :=
    AtCopyRelease.drop ⟨dest, ready⟩ copy nonempty limit env
  rw [← same] at env
  have stored := same.trans written
  have span : Span live 0x4000 4 := kept (by decide)
  have gap : DisjointRead 0x4000 4 array 24 := by
    simpa using ((slots.apart span).flip).field 0 24 (by omega)
  have head : Output.Header main.mem (sp + 56) array (array + 24)
      (array + word (24 * capacity)) := by
    have apart : DisjointRead 0x4000 4 (sp + 56) 24 := away (by decide)
    rw [stored]
    exact stack.after fun i hi => (apart.field i 8 hi).read_store ..
  have null : readLE main.mem array 8 = 0 := by
    rw [stored, DisjointRead.read_store (by simpa using gap.field 0 8 (by decide))]
    exact item.1
  obtain ⟨back, drop, before, w, run, ret, step, link, restore, answer, keptMem⟩ :=
    Verify.finishNullItemFrom (capacity := capacity) (array := array) (response := respond)
      env pc leave head first null slots (releases _ _ _ _)
  refine ⟨w, start, main, back, trace, dest, saved, drop,
    ⟨before, w, run, ret, step, rfl⟩, link, restore, answer, ?_, keptMem⟩
  rw [keptMem.read span, stored, readLE_store32]

/-- A true item returns success, or an unexpected witness its own error. -/
theorem Home.finishTrue (h : Home flags script items empty out) (yes : out.regs 10 = 1)
    (small : script.length ≤ 10000) (sized : Sized items) (nonempty : items ≠ [])
    (limit : items.length ≤ 1000)
    (other : Nonmatching permissions out.mem 0x3000
      (Slots (templateLow sp) sp (fun _ _ => True)))
    (stack : MainStack permissions live out.mem sp array capacity [(ptr, [1])])
    (valid : flags.witness = true → flags.p2sh = true) :
    let accept := !(flags.witness && !empty)
    ∃ result, Finished flags items array capacity [(ptr, [1])] (if accept then 1 else 0)
      (finalCode accept) out result := by
  intro accept
  obtain ⟨truth, test⟩ := h.truth small
  have scan := Verify.MainStack.test (items := []) (ptr := ptr) (bytes := [1])
    stack truth (readable (by decide)) (by decide) h.regs yes (by decide) test
  rw [← h.pc] at scan
  obtain ⟨a, start0, choice⟩ : CheckedArrives permissions out (TopChoice coreRV64VerifyScriptBase
      sp 0x6028 (registers flags) out.regs out.mem true) := scan
  have same := choice.2.1
  have tests := h.templates small other
  have bit := h.bit
  rw [← same] at tests bit
  have safe : ClearSafe coreRV64VerifyScriptBase sp 0x4900 (registers flags) flags.witness := by
    rw [ClearSafe, show registers flags 11 = 0x3000 from rfl]
    exact ⟨away (by decide +kernel), away (by decide), away (by decide), fun _ => away (by decide)⟩
  obtain ⟨witness, _, clean⟩ := resultMasks flags
  obtain ⟨t, path, frame, decision⟩ :=
    routeShort tests safe choice h.source witness bit valid clean
  have trace := start0.trans path
  have env := h.env.routed trace frame (away (by decide)) (away (by decide))
  have text := (h.templates small other).code.executed trace
  have copy := h.copy.routed sized limit frame
  have view := stack.routed frame (kept (by decide)) (kept (by decide))
  obtain ⟨start, publish, entry, mem⟩ := copy.publish text decision frame.2.2.2
  have slot : StatusSlot permissions live sp 0x6028 array (registers flags 15) := fun nz => by
    obtain ⟨one, two, three, four, _⟩ := resultSlot flags nz
    have fit := stack.fits
    have gap := (stack.slots.apart (prior _ two)).flip
    have wide : 0 + 24 ≤ 24 * capacity := by simp at fit; omega
    exact ⟨one, two, three, four, by simpa using gap.field 0 24 wide⟩
  have current := env.reported (code := finalCode accept) (resultSlot flags)
  have saved := copy.reported sized limit (finalCode accept)
  have mainStack := view.reported (code := finalCode accept) slot
  change start.mem = report t.mem (registers flags 15) (finalCode accept) at mem
  rw [← mem] at current saved mainStack
  obtain ⟨main, drops, pc, leave, held⟩ := entry.drop saved nonempty limit current
  rw [← held] at current mainStack
  obtain ⟨back, drop, before, w, run, ret, step, link, restore, answer, keptMem⟩ :=
    leaveMain current pc leave mainStack
  refine ⟨w, start, main, back, trace.trans publish, entry.1, drops, drop,
    ⟨before, w, run, ret, step, rfl⟩, link, restore, answer, ?_, keptMem⟩
  rw [keptMem.read (show Span live 0x4000 4 from kept (by decide)), held, mem]
  change (readLE (storeLE 4 t.mem 0x4000 (finalCode accept)) 0x4000 4).truncate 32 = _
  rw [readLE_store32]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
