import BtcLean.Impl.ISA.X86.VerifyStackRetained
import BtcLean.Impl.ISA.X86.VerifyCopyRequest
import BtcLean.Impl.ISA.X86.VerifyBackupInstall
import BtcLean.Impl.ISA.X86.VerifySplitBranch

/-!
  # The complete x86-64 stack copy between the two interpreter calls

  With P2SH on, VerifyScript copies the stack before it runs the locking
  script. This module runs the array allocation, the copy loop and the
  installation of the new vector. With P2SH off it takes the direct branch.

  Checked claims:
  * Both branches reach +408 with the original stack and the original inputs.
  * The enabled branch owns a separate copy of every item.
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

open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (Sized)
open Core.SequencePool (headers headers_nat)
open VerifyWitness (low resume)
open KeyHash (flagMemory flagRegisters)
open StackItems (Items)

variable {flags : Script.Flags} {sig pk : List UInt8} {tokens : List Script.Token}
  {capacity : Nat} {items : Items} {m : Memory} {empty : Bool} {t u : State}

/-- The path of the copy: one array request, one iteration for each item and
the installation of the new vector. -/
def ViaCopy (capacity : Nat) (items : Items) (t u : State) : Prop :=
  ∃ c b v, CheckedTrace permissions t c ∧ Granted 1302 backup (24 * items.length) c b ∧
    ViaItems 0 (headers capacity) items b v ∧ CheckedTrace permissions v u

/-- The saved P2SH bit alone selects between the copy and the direct branch. -/
def Route (enabled : Bool) (capacity : Nat) (items : Items) (t u : State) : Prop :=
  if enabled then ViaCopy capacity items t u else CheckedTrace permissions t u

/-- The common state before preparing the locking script. -/
structure Joined (flags : Script.Flags) (capacity : Nat) (items : Items) (m : Memory)
    (t u : State) : Prop extends Retained flags capacity items m u where
  /-- The path starts at the successful first return. -/
  path : Route flags.p2sh capacity items t u
  /-- This is the first instruction shared by the two paths. -/
  pc : u.pc = coreAMD64VerifyScriptBase + 408
  /-- The verifier has its original frame and status pointer. -/
  regs : Live sp (registers 9) u.regs

/-- The original flag word selects the caller's P2SH branch. -/
theorem Pushed.selected (h : Pushed flags sig pk tokens capacity items m empty t) :
    (readLE t.mem (sp + 1960#64) 4).truncate 32 &&& 1 = if flags.p2sh then 1 else 0 := by
  rw [h.args.2.2.2.1.2.2.2.1]
  exact (flagRegisters.push flags).2.2

/-- The images of the copy loop are present at the first return. -/
theorem Pushed.copyCode (h : Pushed flags sig pk tokens capacity items m empty t)
    (small : pk.length ≤ 10000) : CopyCode t.mem := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨_, ⟨image, ex, _⟩, span⟩ := Split.caller (sig := sig) small
  have text : Mapped coreAMD64VerifyScriptBase verdictCode t.mem := h.frame.2 image ex span
  have alloc : Mapped coreAMD64OperatorNewBase coreAMD64OperatorNew (flagMemory m empty sig pk) :=
    Core.Legacy.Loader.mapped (i := imageIndex coreAMD64OperatorNewBase) (ordered small)
      rfl (Core.SplitScript.apart (by decide +kernel))
  exact ⟨text, h.frame.2 alloc allocEx (held (by decide +kernel)), h.supply.2⟩

/-- The array request enters the loop with both cursors and the end of the
source in place. -/
theorem startCopy (h : Pushed flags sig pk tokens capacity items m empty t)
    (code : CopyCode t.mem) (few : items.length ≤ 1000) (onFlag : flags.p2sh = true) :
    ∃ c, CheckedTrace permissions t c ∧
      Granted 1302 backup (24 * items.length) c (resume c backup) ∧
      Head 0 (headers capacity) (headers capacity + word (24 * items.length)) (resume c backup) ∧
      readLE c.mem (sp + 1912#64) 8 = word (24 * items.length) ∧
      (readLE c.mem (sp + 1896#64) 4).truncate 32 = 1 ∧ Framed t.mem c.mem sp 1920 := by
  have pos : 0 < items.length := List.length_pos_of_ne_nil h.main.nonempty
  have bit := h.selected
  rw [onFlag] at bit
  have run := requestStackCopy (f := t.flags) (fs := t.fsBase) (depth := items.length) code.text
    (separate (by decide) (by decide +kernel) (.inl (by decide))) (readable (by decide))
    (writable (by decide) (by decide)) h.regs.1 h.regs.2 h.ok bit pos few h.main.header.1
    h.main.header.2.1 (by decide) codeEx
  rw [← h.pc] at run
  obtain ⟨_, c, path, target, thread, stack, bp, err, old, arg, link, slot, bound, size, flag,
    kept⟩ := run
  have trace : CheckedTrace permissions t c := path
  have loc : c.pc = coreAMD64OperatorNewBase := target
  have call : CopyCall permissions coreAMD64VerifyScriptBase sp 1302 (word (24 * items.length)) c :=
    ⟨target, by rw [loc]; exact Eval.preserve trace code.allocator allocEx, loc ▸ allocEx, stack,
      by rw [stack]; decide, slot, link, arg⟩
  have grant := array call pos few
  obtain ⟨_, _, tls, regs, _⟩ := grant.keep
  refine ⟨c, trace, grant, ⟨grant.pc, ⟨tls.trans (thread.trans h.args.1), grant.rsp,
    (regs 5 (by decide)).trans bp, (regs 15 (by decide)).trans (err.trans h.args.2.1)⟩,
    (regs 3 (by decide)).trans old, grant.value, ?_, ?_⟩, size, flag, kept⟩
  · rw [grant.memory]
    exact bound
  intro eq
  have eq := congrArg BitVec.toNat (add_left_cancel (eq.trans (BitVec.add_zero _).symm))
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
  change 24 * items.length = 0 at eq
  omega

/-- The copy leaves the pool's private counter and the import alone. -/
private theorem supply_kept {out : Memory} {n : Nat} (h : Supply m n)
    (keep : Heap.Preserved (occupied backup) sp 1920 m out) : Supply out n := by
  obtain ⟨index, stub, ex, read, jump, ok⟩ := h
  have low : ∀ {a k}, a.toNat + k ≤ 0x4000000 → Span (occupied backup) a k := fun fit =>
    (held fit).mono fun _ x => .inl (lt_of_lt_of_le x (by decide))
  have high : Span (occupied backup) tag 8 :=
    RV64.EngineWitness.interval (by decide) fun x lower _ => .inr (le_trans (by decide) lower)
  refine ⟨?_, keep.mapped (low (by decide +kernel))
    (separate (by decide) (by decide +kernel) (by decide)) stub, ex, read,
    (keep _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans jump, ok⟩
  rw [issued, keep _ _ high (separate (by decide) (by decide) (by decide))]
  exact index

private theorem saves_after {heap out : Memory} {items : Items} (saves : Saves heap 0 items)
    (sized : Sized items) (few : items.length ≤ 1000)
    (writes : Framed heap out (sp + 2016) 24) : Saves out 0 items := by
  intro j hj
  obtain ⟨pos, bound⟩ := sized _ (List.getElem_mem hj)
  have held := saves j hj
  have one := cell_toNat (i := 0 + j) (by omega)
  have two := area_toNat (i := 0 + j) (by omega)
  rw [place, ite_eq_right (List.ne_nil_of_length_pos pos)] at held ⊢
  have start : (sp + 2016).toNat + 24 ≤ 0x4300000 := by decide
  have cellGap : DisjointRead (sp + 2016) 24 (cell (0 + j)) 24 :=
    separate (by decide) (by omega) (.inl (by omega))
  have areaGap : DisjointRead (sp + 2016) 24 (area (0 + j)) items[j].2.length :=
    separate (by decide) (by omega) (.inl (by omega))
  exact ⟨held.1.after fun i hi => writes _ _ (cellGap.field i 8 hi),
    fun i hi => (writes.byte areaGap hi).trans (held.2 i hi)⟩

/-- With P2SH on, the whole copy runs and both stacks are owned at +408. -/
theorem copied (h : Pushed flags sig pk tokens capacity items m empty t)
    (small : pk.length ≤ 10000) (sized : Sized items) (few : items.length ≤ 1000)
    (onFlag : flags.p2sh = true) :
    ∃ u, Joined flags capacity items (flagMemory m empty sig pk) t u := by
  have code := h.copyCode small
  obtain ⟨c, first, grant, head, size, bit, spill⟩ := startCopy h code few onFlag
  have spills : Heap.Preserved (occupied backup) sp 1920 t.mem (resume c backup).mem := by
    rw [grant.memory]
    exact Heap.of_framed spill
  have code' : CopyCode (resume c backup).mem := by
    rw [grant.memory]
    obtain ⟨stub, ex, read, jump, ok⟩ := code.library
    exact ⟨Eval.preserve first code.text codeEx, Eval.preserve first code.allocator allocEx,
      Eval.preserve first stub ex, ex, read,
      (spill _ _ (separate (by decide) (by decide) (by decide))).trans jump, ok⟩
  have source : Sources (resume c backup).mem (headers capacity) items := by
    rw [grant.memory]
    exact fun j hj => (h.sources sized few j hj).after fun a k at' =>
      spill _ _ (separate (by decide) (at'.2.trans (by decide))
        (.inl (le_trans (by decide) at'.1)))
  obtain ⟨v, loop, atExit, caller, vec, saves, within⟩ :=
    copyItems items code' head h.main.nonempty (by omega) source
  have change := within.preserved few
  have prior : Heap.Preserved (occupied backup) sp 1920 t.mem v.mem := spills.trans change
  have slot : ∀ a k, a.toNat + k ≤ 0x4000000 → DisjointRead (sp + 1864#64) 8 a k →
      readLE v.mem a k = readLE c.mem a k := fun a k low gap => by
    rw [← grant.memory]
    exact within a k (initial (held low) (by decide)) gap fun j _ hj =>
      cellInitial (i := j) (by omega) low
  have text : Mapped coreAMD64VerifyScriptBase verdictCode v.mem :=
    prior.mapped ((held (by decide +kernel) : Span live _ _).mono fun _ x =>
      .inl (lt_of_lt_of_le x (by decide)))
      (separate (by decide) (by decide +kernel) (by decide)) code.text
  have phase := backupInstall (base := coreAMD64VerifyScriptBase)
    (f := v.flags) (fs := v.fsBase) text (readable (by decide))
    (writable (by decide) (by decide)) caller.2 vec
    ((slot _ _ (by decide) (separate (by decide) (by decide) (by decide))).trans size) codeEx
  rw [← atExit] at phase
  obtain ⟨_, u, trace, loc, tls, regs, installed, writes⟩ := phase
  have path : CheckedTrace permissions v u := trace
  obtain ⟨args, main, frame⟩ := restored h prior writes (tls.trans caller.1) regs
  refine ⟨u, ⟨args, main, frame, ?_, ?_, ?_⟩, ?_, loc, regs⟩
  · exact (supply_kept h.supply prior).path path
  · rw [ite_eq_left onFlag, writes _ _ (separate (by decide) (by decide) (by decide)),
      slot _ _ (by decide) (separate (by decide) (by decide) (by decide))]
    exact bit
  · rw [ite_eq_left onFlag]
    exact savedStack sized few installed (saves_after saves sized few writes)
  rw [Route, ite_eq_left onFlag]
  exact ⟨c, _, v, first, grant, loop, path⟩

/-- With P2SH off the verifier branches straight to +408. -/
theorem Pushed.skipped (h : Pushed flags sig pk tokens capacity items m empty t)
    (small : pk.length ≤ 10000) (off : flags.p2sh = false) :
    ∃ u, Joined flags capacity items (flagMemory m empty sig pk) t u := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase part t.mem :=
    h.frame.2 ctx.text ctx.exec (held (by decide +kernel))
  have bit := h.selected
  rw [off] at bit
  have run := skipBackupBit (f := t.flags) (fs := t.fsBase) code
    (stackPrefix ctx.safe (by decide)) ctx.read ctx.write h.regs.1 h.regs.2 h.ok bit ctx.exec
  rw [← h.pc] at run
  obtain ⟨_, u, path, pc, thread, regs, writes, bit⟩ := run
  rw [h.args.2.1] at regs
  have zero := VectorFrame.header writes (separate (by decide) (by decide) (by decide)) h.backup
  have same : Framed u.mem u.mem (sp + 2016) 24 := fun _ _ _ => rfl
  obtain ⟨args, main, frame⟩ :=
    restored h (Heap.of_framed writes) same (thread.trans h.args.1) regs
  refine ⟨u, ⟨args, main, frame, h.supply.path path, ?_, ?_⟩, ?_, pc, regs⟩
  · rw [off]
    exact bit
  · rw [off]
    exact zero
  rw [Route, off]
  exact path

/-- Every legal unlocking stack reaches +408 under every consensus word. -/
theorem Pushed.join (h : Pushed flags sig pk tokens capacity items m empty t)
    (small : pk.length ≤ 10000) (sized : Sized items) (few : items.length ≤ 1000) :
    ∃ u, Joined flags capacity items (flagMemory m empty sig pk) t u := by
  cases enabled : flags.p2sh
  · exact h.skipped small enabled
  exact copied h small sized few enabled

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
