import BtcLean.Impl.ISA.RV64.ExecuteTopCheck
import BtcLean.Impl.ISA.RV64.SavedStackCopy
import BtcLean.Impl.ISA.RV64.ScriptHashClosing

/-!
  # Step after the redeem script on RV64

  Checked claims:
  * Step skips the P2SH and witness paths at script index two, also when the
    engine is marked.
  * The index reaches the script count, so Step returns done and nil.
  * The loop then calls the final check, and the check calls PopBool.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm : Word} {d : Nat}

/-- Script index two goes to the plain advance. -/
theorem thirdScript (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (third : readLE m (vm + 152) 8 = 2)
    (closing : Closing m vm d) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 302, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 806 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 2 ∧ t.regs 10 = vm ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, third]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  rv_block mapped
  rcases closing with none | ⟨some_, -, unmarked, -⟩
  · rw [ptr, none]
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl⟩
  rw [ptr]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_block mapped
  rw [ptr, unmarked]
  refine ⟨⟨Nat.mod_one _, read.field 82 1 (by decide)⟩, ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl⟩

/-- The memory after the advance to index three. -/
def finishedThird (m : Memory) (vm : Word) : Memory :=
  storeLE 8 (storeLE 8 (resetCounters m vm) (vm + 152) 3) (vm + 168) 0

/-- The index is then the script count. -/
theorem thirdDone (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (ptr : r 10 = vm)
    (third : r 5 = 2) (size : readLE m (vm + 136) 8 = 3) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 806, r, m⟩ (fun t =>
      t.pc = btcdRV64EngineStepBase + 1168 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 8 (storeLE 8 m (vm + 152) 3) (vm + 168) 0) := by
  simp only [BitVec.ofNat_eq_ofNat] at size
  rv_block mapped
  simp only [ptr, third, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 3 (safe.storeField 152 8 (by decide))
  rv_block image
  simp (disch := decide) only [ptr, DisjointRead.read_field, BitVec.ofNat_eq_ofNat,
    Scan.read_eight, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block image
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have last := image.afterStore 8 0 (safe.storeField 168 8 (by decide))
  rv_block last
  simp (disch := decide) only [DisjointRead.read_field, BitVec.ofNat_eq_ofNat,
    Scan.read_eight, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

/-- All stores are in the engine. -/
theorem finishedThird_framed (m : Memory) (vm : Word) : Framed m (finishedThird m vm) vm 440 := by
  unfold finishedThird resetCounters
  exact Framed.write (by decide) (Framed.write (by decide)
    (Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))))

/-- From the return of DropN, Step returns done and nil. -/
theorem thirdStep (mapped : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m)
    (ex : TextAccess p btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (safe : DisjointRead vm 440 btcdRV64EngineStepBase btcdRV64EngineStep.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (apart : DisjointRead sp 296 vm 440)
    (top : r 2 = sp) (saved : readLE m (sp + 264) 8 = vm)
    (third : readLE m (vm + 152) 8 = 2) (size : readLE m (vm + 136) 8 = 3)
    (closing : Closing m vm d)
    (link : readLE m sp 8 = btcdRV64ExecuteLoopBase + 40) :
    CheckedArrives p ⟨btcdRV64EngineStepBase + 292, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteLoopBase + 40 ∧ t.regs 2 = sp + 256 ∧
      t.regs 27 = r 27 ∧ t.mem = finishedThird m vm ∧
      t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  refine follow (ignoreDrop mapped ex safe frame aligned write align top saved) ?_
  rintro ⟨pc, a, out⟩ ⟨ready, stack, g, ptr, same⟩
  dsimp only at ready stack g ptr same
  subst pc out
  have resets : Framed m (resetCounters m vm) vm 440 := by
    unfold resetCounters
    exact Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))
  have image := resets.mapped safe mapped
  have keep (off : Word) (n : Nat)
      (one : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 160).toNat)
      (two : ∀ i : Fin n, 8 ≤ (off + BitVec.ofNat 64 i.val - 376).toNat) :
      readLE (resetCounters m vm) (vm + off) n = readLE m (vm + off) n :=
    ((DisjointRead.atOffsets vm one).read_store _ _).trans
      ((DisjointRead.atOffsets vm two).read_store _ _)
  refine follow (thirdScript image ex read align ptr
    ((keep _ _ (by decide) (by decide)).trans third)
    (closing.kept (keep _ _ (by decide) (by decide)) (keep _ _ (by decide) (by decide))
      (keep _ _ (by decide) (by decide)))) ?_
  rintro ⟨pc, b, out⟩ ⟨done, rsp, tg, idx, receiver, mem⟩
  dsimp only at done rsp tg idx receiver mem
  subst pc out
  refine follow (thirdDone image ex safe read write align receiver idx
    ((keep _ _ (by decide) (by decide)).trans size)) ?_
  rintro ⟨pc, c, out⟩ ⟨exitPC, sp', g', same⟩
  dsimp only at exitPC sp' g' same
  subst pc
  change out = finishedThird m vm at same
  subst out
  have access : DataAccess p.readable sp 8 :=
    ⟨aligned, by simpa using frame.field 0 8 (by decide)⟩
  have savedLink : readLE (finishedThird m vm) sp 8 = btcdRV64ExecuteLoopBase + 40 :=
    (finishedThird_framed _ _ _ _ (by simpa using apart.flip.field 0 8 (by decide))).trans link
  obtain ⟨_, t, path, _, last, pc, top', thread, endMem, result⟩ :=
    leaveStep ((finishedThird_framed m vm).mapped safe mapped) ex
      (sp'.trans (rsp.trans stack)) savedLink (by decide) access
  exact ⟨t, path.tail last, pc, top', thread.trans (g'.trans (tg.trans g)), endMem, result⟩

/-- The loop calls the final check. -/
theorem lastCheck (mapped : Mapped btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop m)
    (ex : TextAccess p btcdRV64ExecuteLoopBase btcdRV64ExecuteLoop.size)
    (frame : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp + 256) (saved : readLE m (sp + 288) 8 = vm)
    (done : r 10 = 1) (nil : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteLoopBase + 40, r, m⟩ (fun v =>
      v.pc = btcdRV64CheckErrorConditionBase ∧ v.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧
      v.regs 2 = sp + 256 ∧ v.regs 27 = r 27 ∧ v.regs 10 = vm ∧ v.regs 11 = 1 ∧ v.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, BitVec.add_assoc, show (256 : Word) + 32 = 288 from rfl, saved]
  refine ⟨Spend.rvSlot frame aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩

/-- The final check accepts index three of three scripts. -/
theorem thirdPlain
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (last : r 11 = 1)
    (index : readLE m (vm + 152) 8 = 3) (size : readLE m (vm + 136) 8 = 3)
    (closing : Closing m vm d) (tap : readLE m (vm + 424) 8 = 0)
    (depth : readLE m (vm + 296) 8 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 36, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 166 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 5 = 0 ∧ t.regs 6 = 1 ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, tap]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rw [ptr, index, size]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [last, ite_eq_right (by decide)]
  rv_block mapped
  rcases closing with none | ⟨some_, version, -, rfl⟩
  · rw [ptr, none]
    refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
    rw [ite_eq_left (by decide)]
    exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl⟩
  rw [ptr]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some_)]
  rv_block mapped
  rw [ptr, version]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, depth]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl⟩

/-- The final check calls PopBool when CLEANSTACK is off. -/
theorem thirdPop (bound : d + 1 ≤ 1000)
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (safe : DisjointRead sp 296 btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 256) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < sp.toNat)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead sp 296 vm 440) (ptr : r 10 = vm) (last : r 11 = 1)
    (ret : r 1 = btcdRV64ExecuteLoopBase + 60)
    (index : readLE m (vm + 152) 8 = 3) (size : readLE m (vm + 136) 8 = 3)
    (closing : Closing m vm d) (tap : readLE m (vm + 424) 8 = 0)
    (off : readLE m (vm + 0) 4 &&& 32 = 0) (depth : readLE m (vm + 296) 8 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase, r, m⟩ (AtPop m sp vm (r 27)) := by
  have access := Spend.rvSlot (off := 208) (n := 8) write aligned
    (by decide) (by decide) (by decide)
  obtain ⟨⟨pc, a, out⟩, entry, state, top, g, addr, finalArg, mem⟩ :=
    conditionEntry (sp := sp + 208) mapped ex (safe.storeField 208 48 (by decide))
      (write.field 208 48 (by decide)) access.1
      (by rw [BitVec.add_assoc]; exact stack) guard (popRoom write room).2.2
  dsimp only at state top g addr finalArg mem
  rw [ret] at mem
  subst pc out
  have image := (beforePop_framed m sp).mapped safe mapped
  have keep (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :=
    beforePop_framed m sp (vm + off) n (by simpa using apart.field off.toNat n fits)
  obtain ⟨⟨pc, b, out⟩, run, ready, rsp, tg, receiver, nil, done, same⟩ :=
    thirdPlain image ex read align (addr.trans ptr) (finalArg.trans last)
      ((keep _ _ (by decide)).trans index) ((keep _ _ (by decide)).trans size)
      (closing.kept (keep _ _ (by decide)) (keep _ _ (by decide)) (keep _ _ (by decide)))
      ((keep _ _ (by decide)).trans tap) ((keep _ _ (by decide)).trans depth)
  dsimp only at ready rsp tg receiver done same
  subst pc out
  obtain ⟨⟨pc, c, out⟩, test, dest, sp', g', arg, same⟩ :=
    cleanDisabled image ex read align receiver done nil (by rw [keep _ _ (by decide), off])
  dsimp only at dest sp' g' arg same
  subst pc out
  obtain ⟨u, call, target, link, stack', thread, stackPtr, mem⟩ :=
    checkPopTop (Nat.lt_of_le_of_lt bound (by decide)) image ex read align arg
    ((keep 296 8 (by decide)).trans depth)
  exact ⟨u, entry.trans (run.trans (test.trans call)), target, link,
    stack'.trans (sp'.trans (rsp.trans top)), thread.trans (g'.trans (tg.trans g)), stackPtr, mem⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
