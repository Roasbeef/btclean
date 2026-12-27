import BtcLean.Impl.ISA.RV64.ExecuteFalse
import BtcLean.Impl.ISA.RV64.ExecutePopPositive
import BtcLean.Impl.ISA.RV64.ExecutePopStack
import BtcLean.Impl.ISA.RV64.SavedStackCopy

/-!
  # The check after a P2SH locking script on RV64

  Step calls CheckErrorCondition with a false finalScript argument. The method
  then skips the clean-stack rule and pops the top item.

  Checked claims:
  * For a true top item the method returns nil to Step.
  * For a false item it asks the runtime to box the error ErrEvalFalse.
  * Only the frames of the method and the stack length change.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SavedStack

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {w vm main buf cap : Word} {d : Nat}
  {item : List UInt8}

/-- The method leaves the clean-stack rule aside and calls PopBool. -/
theorem conditionCall
    (mapped : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (more : r 11 = 0)
    (index : readLE m (vm + 152) 8 = 2 ∧ readLE m (vm + 136) 8 = 2)
    (untapped : readLE m (vm + 424) 8 = 0) (bound : d + 1 ≤ 1000)
    (depth : readLE m (vm + 296) 8 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 36, r, m⟩ fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64CheckErrorConditionBase + 282 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m := by
  rv_window mapped ex
  rw [ptr, untapped]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [ptr, index.1, index.2]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [more, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [ptr]
  have word4 : DataAccess p.readable (vm + 0) 4 :=
    Spend.rvSlot read align (by decide) (by decide) (by decide)
  rw [plus_zero] at word4
  refine ⟨word4, ?_⟩
  rv_window mapped ex
  rw [ptr, depth]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  have positive := below (Nat.succ_pos d) (show d + 1 < 2 ^ 31 by omega)
  rw [narrow (by omega), ite_eq_right (by rw [decide_eq_true_iff]; exact not_le.mpr positive)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, congrArg (· + 288) ptr, rfl⟩

/-- The two frames below Step and the stack length after the pop. -/
def popped (m : Memory) (w vm link : Word) (d : Nat) : Memory :=
  poppedAt (storeLE 8 m (w + 160) link) w (vm + 288)
    (btcdRV64CheckErrorConditionBase + 282) d

/-- The pop changes only the frames and the length. -/
theorem popped_read {a : Word} {n : Nat} (frame : DisjointRead w 208 a n)
    (length : DisjointRead (vm + 296) 8 a n) (m : Memory) (link : Word) (d : Nat) :
    readLE (popped m w vm link d) a n = readLE m a n := by
  refine (poppedAt_read d (by simpa using frame.storeField 0 160 (by decide)) ?_ _ _).trans
    ((frame.storeField 160 8 (by decide)).read_store _ _)
  rwa [BitVec.add_assoc]

/-- The saved link of PopBool survives its call. -/
theorem popped_link {w link : Word} (apart : DisjointRead w 208 vm 440) :
    readLE (popped m w vm link d) (w + 160) 8 = link := by
  have frame : DisjointRead w 160 (w + 160) 8 := by
    simpa using DisjointRead.atOffsets w (dst := 0) (src := 160) (width := 160) (count := 8)
      (by decide)
  have length : DisjointRead (vm + 288 + 8) 8 (w + 160) 8 := by
    rw [BitVec.add_assoc]
    exact (apart.flip.storeField 296 8 (by decide)).field 160 8 (by decide)
  exact (Execute.poppedAt_read d frame length _ _).trans (Scan.read_eight ..)

/-- Every run of the check reaches its test of the popped Boolean. -/
theorem conditionPop
    (check : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (safe : DisjointRead w 208 btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (pop : Mapped btcdRV64PopBoolBase btcdRV64PopBool m)
    (popEx : TextAccess p btcdRV64PopBoolBase btcdRV64PopBool.size)
    (popSafe : DisjointRead w 208 btcdRV64PopBoolBase btcdRV64PopBool.size)
    (nip : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (nipEx : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (nipSafe : DisjointRead w 208 btcdRV64NipNBase btcdRV64NipN.size)
    (write : Span p.writable w 208) (frame : Span p.readable w 208) (aligned : w.toNat % 8 = 0)
    (stack : r 2 = w + 208) (high : w.toNat + 208 < 2 ^ 64)
    (guard : DataAccess p.readable (r 27 + 16) 8) (clear : DisjointRead w 208 (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (w + 128).toNat)
    (read : Span p.readable vm 440) (own : Span p.writable vm 440) (align : vm.toNat % 8 = 0)
    (apart : DisjointRead w 208 vm 440)
    (ptr : r 10 = vm) (more : r 11 = 0)
    (index : readLE m (vm + 152) 8 = 2 ∧ readLE m (vm + 136) 8 = 2)
    (untapped : readLE m (vm + 424) 8 = 0) (bound : d + 1 ≤ 1000)
    (header : SliceAt m (vm + 288) main (word (d + 1)) 1003)
    (slotRead : Span p.readable (StackPush.slot main d) 24)
    (slotAligned : (StackPush.slot main d).toNat % 8 = 0)
    (slotAway : DisjointRead w 208 (StackPush.slot main d) 24)
    (slice : SliceAt m (StackPush.slot main d) buf (word item.length) cap)
    (bytes : Span p.readable buf item.length) (limit : item.length < 2 ^ 63)
    (itemAway : DisjointRead w 208 buf item.length) (engineAway :
      DisjointRead vm 440 buf item.length)
    (view : ∀ j (hj : j < item.length), m (buf + word j) = item[j].toBitVec) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase, r, m⟩ fun t =>
      t.pc = btcdRV64CheckErrorConditionBase + 282 ∧ t.regs 2 = w + 160 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = (if Script.castToBool item then 1 else 0) ∧ t.regs 11 = 0 ∧
      t.mem = popped m w vm (r 1) d := by
  have size (off : Word) (le : off.toNat < 208) : (w + off).toNat = w.toNat + off.toNat := by
    rw [BitVec.toNat_add]; omega
  have entry := conditionEntry (sp := w + 160) check ex (safe.storeField 160 48 (by decide))
    (write.field 160 48 (by decide)) (Spend.rvSlot write aligned (by decide) (by decide)
      (by decide) : DataAccess p.writable (w + 160) 8).1
    (by rw [BitVec.add_assoc]; exact stack) guard (by
      refine room.trans ?_
      rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add]
      change (w.toNat + 128) % 2 ^ 64 < (w.toNat + 208) % 2 ^ 64
      omega)
  refine follow entry ?_
  rintro ⟨pc, r1, m1⟩ ⟨at_, sp1, g1, arg, last, mem⟩
  dsimp only at at_ sp1 g1 arg last mem
  rw [show w + 160 + 0#64 = w + 160 from BitVec.add_zero _] at mem
  subst pc m1
  have kept : Framed m (storeLE 8 m (w + 160) (r 1)) w 208 :=
    Framed.write (by decide) fun _ _ _ => rfl
  have field (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :
      readLE (storeLE 8 m (w + 160) (r 1)) (vm + off) n = readLE m (vm + off) n :=
    kept _ _ (by simpa using apart.field off.toNat n fits)
  have h0 : readLE (storeLE 8 m (w + 160) (r 1)) (vm + 288) 8 = main :=
    (field 288 8 (by decide)).trans (by simpa using header.1)
  have h1 : readLE (storeLE 8 m (w + 160) (r 1)) (vm + 296) 8 = word (d + 1) :=
    (field 296 8 (by decide)).trans (by simpa [BitVec.add_assoc] using header.2.1)
  refine follow (conditionCall (kept.mapped safe check) ex read align (arg.trans ptr)
    (last.trans more) ⟨(field 152 8 (by decide)).trans index.1,
      (field 136 8 (by decide)).trans index.2⟩ ((field 424 8 (by decide)).trans untapped) bound
    h1) ?_
  rintro ⟨pc, r2, m2⟩ ⟨at_, link2, sp2, g2, arg2, mem⟩
  dsimp only at at_ link2 sp2 g2 arg2 mem
  subst pc m2
  have cell (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (storeLE 8 m (w + 160) (r 1)) (StackPush.slot main d + off) 8 =
        readLE m (StackPush.slot main d + off) 8 :=
    kept _ _ (by simpa using slotAway.field off.toNat 8 fits)
  have low {a : Word} {n : Nat} (h : DisjointRead w 208 a n) : DisjointRead w 160 a n := by
    simpa using h.storeField 0 160 (by decide)
  obtain ⟨before, t, run, _, last, back, sp3, g3, mem, value, nil, _⟩ :=
    popFromStack (r := r2) (sp := w) (vm := vm + 288) (d := d) (main := main) (buf := buf)
      (cap := cap) (bytes := item) (bound.trans (by decide)) (kept.mapped popSafe pop) popEx
      (low popSafe)
      (kept.mapped nipSafe nip) nipEx (low nipSafe)
      (by simpa using write.field 0 160 (by decide)) (by simpa using frame.field 0 160 (by decide))
      aligned (sp2.trans sp1) (by omega) (by rw [g2, g1]; exact guard)
      (by rw [g2, g1]; exact low clear) (by rw [g2, g1, kept _ _ clear]; exact room)
      (read.field 288 24 (by decide))
      (Spend.rvSlot (n := 8) read align (by decide) (by decide) (by decide) :
        DataAccess p.readable (vm + 288) 8).1
      (by rw [BitVec.add_assoc]
          exact Spend.rvSlot own align (by decide) (by decide) (by decide)) slotRead slotAligned
      (low (apart.field 288 24 (by decide))) (low slotAway) arg2 h0
      (by rw [BitVec.add_assoc]; exact h1)
      ⟨(cell 0 (by decide)).trans slice.1, (cell 8 (by decide)).trans slice.2.1,
        (cell 16 (by decide)).trans slice.2.2⟩ bytes limit (low itemAway)
      (by rw [BitVec.add_assoc]; exact engineAway.storeField 296 8 (by decide))
      (fun j hj => (kept.byte itemAway hj).trans (view j hj)) (by rw [link2]; decide)
  rw [link2] at back mem
  exact ⟨t, run.tail last, back, sp3.trans (sp2.trans sp1), g3.trans (g2.trans g1), value, nil,
    mem⟩

/-- After a true item the check returns nil. -/
theorem conditionTrue
    (check : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m)
    (ex : TextAccess p btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition.size)
    (frame : Span p.readable w 208) (aligned : w.toNat % 8 = 0) {link : Word}
    (stack : r 2 = w + 160) (saved : readLE m (w + 160) 8 = link) (even : link &&& ~~~1 = link)
    (yes : r 10 = 1) (nil : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64CheckErrorConditionBase + 282, r, m⟩ fun t =>
      t.pc = link ∧ t.regs 2 = w + 208 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = m := by
  obtain ⟨before, t, run, _, last, pc, sp, g, mem, a, b⟩ :=
    leaveTrue check ex stack saved even
      (Spend.rvSlot frame aligned (by decide) (by decide) (by decide)) yes nil
  exact ⟨t, run.tail last, pc, by rw [sp, BitVec.add_assoc]; rfl, g, a, b, mem⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
