import BtcLean.Impl.ISA.X86.VerifyStackHome
import BtcLean.Impl.ISA.X86.VerifyStackSavedRelease
import BtcLean.Impl.ISA.X86.VerifyStackView
import BtcLean.Impl.ISA.X86.VerifyStackTest
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodFalseRoute
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodPublishSaved
import BtcLean.Impl.ISA.X86.VerifySequencePoolReader

/-!
  # The x86-64 VerifyScript after a script that leaves one item

  The verifier tests the item, tests the locking script against the
  templates, stores its status, releases both stacks and returns.

  Checked claims:
  * An empty item returns zero with error two.
  * The byte one returns one unless an unexpected witness is present.
  * Every allocation of the copy and of the main stack is released once.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (savedFrom)
open KeyHash (flagRegisters)
open KeyHash.Backup (ReleaseFrame statusSlot)
open StackItems (Items)
open StackCopy (DataAllocation)

variable {flags : Script.Flags} {items last : Items} {empty yes : Bool} {out start main : State}
  {array bound ptr code : Word} {capacity : Nat}

/-- With P2SH enabled every saved payload and the saved array are released. -/
def CopyDropped (flags : Script.Flags) (items : Items) (out main : State) : Prop :=
  if flags.p2sh then ∃ start, CheckedTrace permissions out start ∧
    start.pc = coreAMD64VerifyScriptBase + 645 ∧ SavedDeleted items start main
  else CheckedTrace permissions out main

/-- The verifier's run from the interpreter's return to its own caller. -/
structure Finished (flags : Script.Flags) (items : Items) (array : Word) (capacity : Nat)
    (last : Items) (yes : Bool) (code : Word) (out result : State) : Prop where
  /-- The copy, the remaining items and the main array are released. -/
  path : ∃ main back, CopyDropped flags items out main ∧
    StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array capacity
      last main back ∧ Returns permissions back (· = result)
  /-- Control is at the caller's return address. -/
  pc : result.pc = 0x5000
  /-- The thread base is unchanged. -/
  tls : result.fsBase = 0x6000
  /-- The caller's saved registers are restored. -/
  regs : GetOp.Restored (flagRegisters flags) result.regs
  /-- RAX holds the verdict. -/
  verdict : result.regs 0 = Verify.answer yes
  /-- The caller can read the reason. -/
  status : (readLE result.mem (registers 9) 4).truncate 32 = code.truncate 32

/-- The verifier is at its main stack's destructor. -/
structure AtMain (flags : Script.Flags) (items : Items) (array bound code : Word) (yes : Bool)
    (out main : State) : Prop where
  /-- The copy has been released if there was one. -/
  dropped : CopyDropped flags items out main
  /-- Control is at the destructor. -/
  pc : main.pc = coreAMD64VerifyScriptBase + 750
  /-- The frame, the bounds and the verdict are in place. -/
  frame : ReleaseFrame flags array bound yes main
  /-- Only the frame and the status word were written. -/
  route : Routed out.mem main.mem sp (registers 9) code

/-- Without P2SH the status branch goes straight to the main destructor. -/
theorem Home.direct (h : Home flags items empty out) (bit : flags.p2sh = false)
    (path : CheckedTrace permissions out main) (pc : main.pc = coreAMD64VerifyScriptBase + 750)
    (tls : main.fsBase = 0x6000) (leave : Leaving sp array bound yes main.regs)
    (route : Routed out.mem main.mem sp (registers 9) code) :
    AtMain flags items array bound code yes out main :=
  ⟨by rw [CopyDropped, ite_eq_right (by simp [bit])]; exact path, pc,
    ⟨h.env.routed path route statusSlot, tls, leave⟩, route⟩

/-- With P2SH the status branch releases the whole copy first. -/
theorem Home.saved (h : Home flags items empty out) (bit : flags.p2sh = true)
    (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    (path : CheckedTrace permissions out start)
    (pc : start.pc = coreAMD64VerifyScriptBase + 645) (tls : start.fsBase = 0x6000)
    (leave : Leaving sp array bound yes start.regs) (base : start.regs 14 = backup)
    (stop : readLE start.mem (sp + 1928#64) 8 = cell items.length)
    (width : readLE start.mem (sp + 1952#64) 8 = cell items.length - backup)
    (route : Routed out.mem start.mem sp (registers 9) code) :
    ∃ main, AtMain flags items array bound code yes out main := by
  have copy := h.copy
  rw [ite_eq_left bit] at copy
  have entries := copy.contents (out := start.mem) fun a k away => route.preserved _ _
    ⟨away _ _ (held (by decide)), fun _ => away _ _ (held (by decide))⟩
  have frame : ReleaseFrame flags array bound yes start :=
    ⟨h.env.routed path route statusSlot, tls, leave⟩
  obtain ⟨main, drops, site, ready, keep⟩ := releaseSaved entries
    (fun _ member => (copy.owned.fresh member).1.1) nonempty limit frame pc base stop
    (width.trans (by rw [cell, BitVec.add_comm, BitVec.add_sub_cancel]))
  obtain ⟨before, fixed, cap, writes⟩ := route
  refine ⟨main, ?_, site, ready, before, fixed, cap,
    fun a k gap => (keep _ _ gap).trans (writes _ _ gap)⟩
  rw [CopyDropped, ite_eq_left bit]
  exact ⟨start, path, pc, drops⟩

/-- The main destructor's release and return give the public result. -/
theorem AtMain.finish (h : AtMain flags items array bound code yes out main)
    (run : ∃ back, StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array
        capacity last main back ∧
      Returns permissions back (fun t => t.pc = 0x5000 ∧ t.fsBase = main.fsBase ∧
        GetOp.Restored (flagRegisters flags) t.regs ∧ t.regs 0 = Verify.answer yes ∧
        Verify.Retained live sp main.mem t.mem)) :
    ∃ result, Finished flags items array capacity last yes code out result := by
  obtain ⟨back, deleted, before, result, trace, dec, step, pc, tls, regs, verdict, same⟩ := run
  refine ⟨result, ⟨main, back, h.dropped, deleted, before, result, trace, dec, step, rfl⟩, pc,
    tls.trans h.frame.tls, regs, verdict, ?_⟩
  rw [same _ _ (held (a := registers 9) (by decide))
    ((statusSlot (by decide : registers 9 ≠ 0)).2.flip.storeField 1864 104 (by decide))]
  exact h.route.status statusSlot (by decide)

/-- A readable array has a readable start. -/
private theorem headSpan {n k : Nat} (span : UserSpan permissions.readable array n) (fit : k ≤ n) :
    UserSpan permissions.readable array k := by
  have := span.field 0 k (by omega)
  rwa [show array + BitVec.ofNat 64 0 = array from BitVec.add_zero _] at this

/-- With one empty item the main destructor releases only the array. -/
theorem finishEmpty (frame : ReleaseFrame flags array (array + 24) false main)
    (pc : main.pc = coreAMD64VerifyScriptBase + 750) (room : 0 < capacity)
    (empty : readLE main.mem array 8 = 0)
    (limit : readLE main.mem (sp + 2000#64) 8 = array + word (24 * capacity))
    (slots : DataAllocation live permissions array (24 * capacity)) :
    ∃ back, StackDeleted permissions live respond coreAMD64VerifyScriptBase sp array capacity
        [] main back ∧
      Returns permissions back (fun t => t.pc = 0x5000 ∧ t.fsBase = main.fsBase ∧
        GetOp.Restored (flagRegisters flags) t.regs ∧ t.regs 0 = Verify.answer false ∧
        Verify.Retained live sp main.mem t.mem) := by
  have env := frame.env
  rw [← frame.tls] at env
  have start := destroyFirst (f := main.flags) (fs := main.fsBase) env.code.1 frame.bounds
    (by simp) (headSpan slots.1.2.1 (by omega)) empty env.code.2.1
  rw [← pc] at start
  obtain ⟨_, t, path, next, fs, mem, state, cursor, _⟩ := start
  obtain ⟨back, deleted, result⟩ :=
    finishStackArray (s := t) (by rw [fs, mem]; exact env) next state cursor
      (by rw [mem]; exact limit) slots (stackReleases (array := array) (count := capacity) [] t)
  rw [StackDeleted] at deleted
  obtain ⟨call, req, reply⟩ := deleted
  refine ⟨back, ?_, by rw [fs, mem] at result; exact result⟩
  rw [StackDeleted]
  exact ⟨call, ⟨path.trans req.1, by rw [← fs, ← mem]; exact req.2.1, req.2.2⟩, reply⟩

/-- The truth test's instructions are loaded. -/
theorem Home.truth (h : Home flags items empty out) :
    Mapped coreAMD64VerifyScriptBase truthCode out.mem ∧
      UserSpan permissions.executable coreAMD64VerifyScriptBase truthCode.size :=
  have code := truthPrefix h.tests.text (held (by decide +kernel))
  ⟨code.1, code.2.1⟩

/-- An empty item returns failure with error two. -/
theorem Home.finishFalse (h : Home flags items empty out) (success : out.regs 0 = 1)
    (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    (stack : Output.Header out.mem (sp + 1984#64) array (array + 24)
      (array + word (24 * capacity)))
    (item : Output.Header out.mem array 0 0 0) (room : 0 < capacity)
    (slots : DataAllocation live permissions array (24 * capacity)) :
    ∃ result, Finished flags items array capacity [] false 2 out result := by
  obtain ⟨code, ex⟩ := h.truth
  have stop := stack.2.1
  rw [BitVec.add_assoc] at stop
  have low : array + 24 + -24 = array := by
    rw [BitVec.add_assoc, show (24 : Word) + -24 = 0#64 by decide, BitVec.add_zero]
  have high : array + 24 + -16 = array + 8 := by rw [BitVec.add_assoc]; rfl
  have view : Core.ScriptRange out.mem 0 0 [] := ⟨by decide, by decide, by simp⟩
  have read : UserSpan permissions.readable 0 0 := ⟨by decide, fun i hi => by omega⟩
  have test := topItem (f := out.flags) (fs := out.fsBase) code (readable (by decide))
    (writable (by decide) (by decide)) h.top h.regs.1 h.regs.2 success stack.1 stop (by simp)
    (by rw [low]; exact headSpan slots.1.2.1 (by omega))
    (by rw [high]; exact slots.1.2.1.field 8 8 (by omega))
    (by rw [low]; exact item.1) (by rw [high]; exact item.2.1) view read ex
  rw [← h.pc] at test
  obtain ⟨_, ⟨pc, rs, f, mem, seg⟩, path, dest, same, tls, args, stop, start, _⟩ := test
  dsimp only at dest same tls args stop start
  replace dest : pc = coreAMD64VerifyScriptBase + 592 := dest
  replace tls : seg = 0x6000 := tls.trans h.tls
  subst pc mem seg
  have env := h.env
  obtain ⟨main, final⟩ : ∃ main, AtMain flags items array (array + 24) 2 false out main := by
    have copy := h.copy
    cases bit : flags.p2sh
    · rw [ite_eq_right (by simp [bit])] at copy
      obtain ⟨first, second, cap⟩ := copy
      rw [BitVec.add_assoc] at second cap
      obtain ⟨_, main, run, site, thread, leave, route⟩ :=
        routeFalse (f := f) (fs := 0x6000) env.code.1 env.access env.write statusSlot
          ⟨first, second, cap⟩ args start stop env.code.2.1
      exact ⟨main, h.direct bit (path.trans run) site thread leave route⟩
    rw [ite_eq_left bit] at copy
    obtain ⟨_, _, run, site, thread, leave, base, last, width, route⟩ :=
      KeyHash.Backup.routeFalseSavedPair (dst := backup) (f := f) (fs := 0x6000) env.code.1 env.access env.write
        statusSlot copy.header args start stop env.code.2.1
    exact h.saved bit nonempty limit (path.trans run) site thread leave base last width route
  refine final.finish (finishEmpty final.frame final.pc room ?_ ?_ slots)
  · have kept (a : Word) (k : Nat) (span : Span live a k) : DisjointRead a k array 8 := by
      simpa using (slots.apart span).flip.field 0 8 (by omega)
    exact (final.route.preserved _ _ ⟨kept _ _ (held (by decide)),
      fun _ => kept _ _ (held (by decide))⟩).trans item.1
  have bound := stack.2.2
  rw [BitVec.add_assoc] at bound
  obtain ⟨_, _, unchanged, spill⟩ := final.route
  have gap : DisjointRead sp 1968 (sp + 2000#64) 8 :=
    separate (by decide) (by decide) (by decide)
  rw [spill _ _ gap, report_read statusSlot _ _ _ _ (by decide), unchanged]
  exact bound

/-- A true item returns success, or an unexpected witness its own error. -/
theorem Home.finishTrue (h : Home flags items empty out) (success : out.regs 0 = 1)
    (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    (stack : MainStack permissions live out.mem sp array capacity [(ptr, [1])])
    (valid : flags.witness = true → flags.p2sh = true) :
    let accept := !flags.witness || empty
    ∃ result, Finished flags items array capacity [(ptr, [1])] accept (finalCode accept) out
      result := by
  intro accept
  obtain ⟨code, ex⟩ := h.truth
  have stop := stack.header.2.1
  rw [BitVec.add_assoc] at stop
  have test := MainStack.test (items := []) (ptr := ptr) (bytes := [1]) (f := out.flags)
    (fs := out.fsBase) stack code (readable (by decide)) (writable (by decide) (by decide)) h.top
    h.regs.1 h.regs.2 success (by decide) ex
  rw [← h.pc] at test
  obtain ⟨_, ⟨pc, rs, f, mem, seg⟩, path, dest, same, tls, args, _, _, yes⟩ := test
  dsimp only at dest same tls args yes
  replace dest : pc = coreAMD64VerifyScriptBase + 950 := dest
  replace tls : seg = 0x6000 := tls.trans h.tls
  subst pc mem seg
  have bound : stackEnd array [(ptr, [(1 : UInt8)])] = array + 24 := rfl
  rw [bound] at stop
  obtain ⟨_, mid, checks, chosen⟩ :=
    chooseMiss (f := f) h.tests (h.inputs array (array + 24) stack.header.1 stop) ⟨args, yes⟩ valid
  obtain ⟨main, final⟩ :
      ∃ main, AtMain flags items array (array + 24) (finalCode accept) accept out main := by
    have copy := h.copy
    cases bit : flags.p2sh
    · rw [ite_eq_right (by simp [bit])] at copy
      obtain ⟨first, second, cap⟩ := copy
      rw [BitVec.add_assoc] at second cap
      obtain ⟨heap, temp, decision⟩ := chosen
      have text := (h.tests.text.after (Verify.cleared_frame out.mem sp flags.witness)).after temp.whole
      obtain ⟨_, main, run, pc, thread, leave, route⟩ :=
        publish text.1 h.tests.read h.tests.write statusSlot
          (Verify.Backup.after ⟨first, second, cap⟩ temp) decision text.2.1
      refine ⟨main, h.direct bit (path.trans (checks.trans run)) pc thread leave ?_⟩
      rw [route]
      exact temp.routed _ _
    rw [ite_eq_left bit] at copy
    obtain ⟨_, _, run, site, thread, leave, base, last, width, route⟩ :=
      KeyHash.Backup.publishSavedPair (dst := backup) h.tests.text h.tests.read h.tests.write
        statusSlot copy.header chosen
    exact h.saved bit nonempty limit (path.trans (checks.trans run)) site thread leave base last
      width route
  have env := final.frame.env
  rw [← final.frame.tls] at env
  obtain ⟨cap, contents⟩ := stack.routed final.route statusSlot (held (by decide)) fun _ =>
    held (a := registers 9) (by decide)
  exact final.finish (finishStack env (fun _ good => good) (held (by decide)) final.pc
    final.frame.bounds cap stack.nonempty stack.fits stack.storage.2.2 stack.storage.2.1 contents
    (stackReleases (array := array) (count := capacity) [(ptr, [1])] main))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
