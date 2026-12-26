import BtcLean.Impl.ISA.RV64.KeyPathLooked
import BtcLean.Impl.ISA.RV64.KeyPathTurned
import BtcLean.Impl.ISA.RV64.ProgramPassed
import BtcLean.Impl.ISA.RV64.ProgramServed
import BtcLean.Impl.ISA.RV64.ScriptHashLock

/-!
  # From the end of a Taproot locking script to verifyWitnessProgram on RV64

  Step checks the top item, looks up the witness of the input and calls
  verifyWitnessProgram. This part is the same for every Taproot spend.

  Checked claims:
  * If every run of verifyWitnessProgram returns a verdict to Step, every run
    from the end of the locking script gets it.
  * The engine names the third script, and the words of Step's frame that its
    callers read are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.SavedStack (front)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify checkedRun witnessCall upper upperFrame
  upperOwned)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {a : StackArea}
  {g vm wit main buf icap : Word} {n i cost : Nat} {m heap : Memory} {r : Nat → Word}
  {key : List UInt8} {ok : Prop}

/-- Every run from the end of the locking script gets the verdict of
verifyWitnessProgram. -/
theorem stepTurn (f : GoFrame p H a g I m m) (cached : writerAssert.Cached p H m)
    (own : GoOwned p H a I vm 440 m) (align : vm.toNat % 8 = 0)
    (items : GoOwned p H a I main (24 * 1003) m) (mainAligned : main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (deep : 1080 ≤ a.depth) (slots : 296 ≤ a.top)
    (step : Linked p I m (btcdRV64EngineStepBase, btcdRV64EngineStep))
    (check : Linked p I m (btcdRV64CheckErrorConditionBase, btcdRV64CheckErrorCondition))
    (pop : Linked p I m (btcdRV64PopBoolBase, btcdRV64PopBool))
    (nip : Linked p I m (btcdRV64NipNBase, btcdRV64NipN))
    (top : r 2 = a.sp) (thread : r 27 = g) (saved : readLE m (a.sp + word 264) 8 = vm)
    (index : readLE m (vm + word 152) 8 = 1) (unmarked : readLE m (vm + word 82) 1 = 0)
    (untapped : readLE m (vm + word 424) 8 = 0) (length : readLE m (vm + word 136) 8 = 2)
    (stack : readLE m (vm + word 288) 8 = main ∧ readLE m (vm + word 296) 8 = 2 ∧
      readLE m (vm + word 304) 8 = 1003)
    (last : NewEngine.SliceAt m (StackPush.slot main 1) buf (word key.length) icap)
    (result : Span I buf key.length ∧ Span p.readable buf key.length)
    (view : Stored buf key m) (yes : Script.castToBool key = true) (size : key.length = 32)
    (program : readLE m (vm + word 392) 8 ≠ 0)
    (look : Looked p I vm wit i n m)
    (left : cost ≤ H.room m)
    (run : ∀ s, Called p H a g I vm wit n cost m s → Served p lib (fun t => ∃ o,
      KeyPassed p H ⟨a.sp, a.depth, 40⟩ g (fun x => I x ∨ upper a x) vm o
        (btcdRV64EngineStepBase + 768) cost ok s.mem t) s) :
    Served p lib (fun t => ∃ o, KeyTurned p H a g I vm o cost ok m t)
      ⟨btcdRV64EngineStepBase + 292, r, m⟩ := by
  obtain ⟨tx, lined, number, count_, table⟩ := look
  refine .block (checkedRun f cached own align items mainAligned apart (by omega) slots step check
    pop nip top thread saved index unmarked untapped length stack last result view yes
    (by omega) program) fun s1 done => ?_
  obtain ⟨pc, r1, m1⟩ := s1
  obtain ⟨at1, sp1, g1, nil, f1, grown, cached1, index1, count1, field, slot⟩ := done
  dsimp only at at1 sp1 g1 nil f1 grown cached1 index1 count1 field slot
  subst pc
  have get (off k : Nat)
      (fits : off + k ≤ 440 ∧ (off + k ≤ 152 ∨ 168 ≤ off) ∧ (off + k ≤ 296 ∨ 304 ≤ off) ∧
        (off + k ≤ 376 ∨ 384 ≤ off)) : readLE m1 (vm + word off) k = readLE m (vm + word off) k :=
    field off k fits.1 fits.2.1 fits.2.2.1 fits.2.2.2
  have head : ∀ x, Head I vm x → m1 x = m x :=
    head_kept f1.same fun off k low high => get off k (by omega)
  have both : ∀ x, p.readable x ∧ Head I vm x → m1 x = m x := fun x h => head x h.2
  have row : TxRead.entry m1 (vm + 8 + 8) i = TxRead.entry m (vm + 8 + 8) i :=
    entry_kept both tx number.2
  have record : Span (fun x => p.readable x ∧ Head I vm x)
      (TxRead.entry m (vm + 8 + 8) i) 96 := tx.input _ number.2
  have even : (TxRead.entry m (vm + 8 + 8) i).toNat % 8 = 0 :=
    lined.input _ number.2
  have chosen : readLE m (vm + 72) 8 = word i := number.1
  have bound : (word i).toNat < (readLE m (vm + 24) 8).toNat := by
    have lt := number.2
    have : TxRead.count m (vm + 8 + 8) = (readLE m (vm + 24) 8).toNat := by
      rw [TxRead.count, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    change i < TxRead.count m (vm + 8 + 8) at lt
    rw [this] at lt
    exact (Nat.mod_le _ _).trans_lt lt
  have f1' := f1.rebase
  have own1 := own.after grown
  have more : ∀ x, I x → I x ∨ upper a x := fun _ => .inl
  have now {b : Word × Array (BitVec 8)} (l : Linked p I m b) :
      Linked p (fun x => I x ∨ upper a x) m1 b := ⟨l.1, l.2.1.mono more, l.now f1⟩
  have slotAt : readLE m1 (readLE m1 (vm + 8 + 8) 8 + word (8 * i)) 8 =
      TxRead.entry m (vm + 8 + 8) i := row
  have pointer : DataAccess p.readable
      (readLE m1 (vm + 8 + 8) 8 + word (8 * i)) 8 := by
    have base : readLE m1 (vm + 8 + 8) 8 = readLE m (vm + 8 + 8) 8 :=
      TxRead.Spans.keep both (tx.header.field 8 8 (by decide))
    rw [base]
    have low := number.2
    have span := tx.ins.field (8 * i) 8 (by omega)
    have even : (readLE m (vm + 8 + 8) 8).toNat % 8 = 0 := lined.ins
    refine ⟨?_, span.mono fun _ h => h.1⟩
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  generalize TxRead.entry m (vm + 8 + 8) i = q at table row count_ record even slotAt
  have rowHead (off k : Nat) (fits : off + k ≤ 96) :
      readLE m1 (q + word off) k = readLE m (q + word off) k :=
    TxRead.Spans.keep both (record.field off k fits)
  have read : Span p.readable a.sp 296 := front (f.held.base f.held.read) slots
  have header : NewEngine.SliceAt m1 (q + 64) wit (word n) (readLE m1 (q + 80) 8) := by
    have x1 : readLE m1 (q + 64) 8 = wit := (rowHead 64 8 (by decide)).trans table
    have x2 : readLE m1 (q + 72) 8 = word n :=
      (rowHead 72 8 (by decide)).trans count_
    simp only [NewEngine.SliceAt, BitVec.add_assoc]
    exact ⟨by simpa using x1, x2, rfl⟩
  refine Served.block (witnessCall (rows := readLE m1 (vm + 8 + 8) 8)
    (count := readLE m1 (vm + 24) 8) (n := i) (now step).2.2 step.1 read f.aligned own.read
    align sp1 nil ((slot 264 (by omega)).trans saved) ⟨by rw [BitVec.add_assoc]; rfl, rfl⟩
    ((get 72 8 (by decide)).trans chosen)
    (bound.trans_eq (congrArg BitVec.toNat (get 24 8 (by decide)).symm)) pointer slotAt
    ((front record (by decide)).mono fun _ h => h.1) even header) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc2, link2, sp2, g2, b10, b11, b12, b13, mem2⟩
  dsimp only at pc2 link2 sp2 g2 b10 b11 b12 b13 mem2
  subst pc2 mem2
  refine Served.mono (run _ ⟨rfl, sp2, g2.trans g1, link2, ⟨b10, b11, b12⟩, upperFrame f1' slots,
    cached1, upperOwned own1 f1' slots, left.trans (by simpa using grown.room), head,
    fun off k fits part => get off k (by omega)⟩) ?_
  rintro t ⟨o, done⟩
  have total : H.Grown (cost) m t.mem := by
    simpa using grown.trans done.grown
  have area (off k : Nat) (above : 40 ≤ off) (fits : off + k ≤ a.top) :
      Span (fun x => I x ∨ upper a x) (a.sp + word off) k := by
    have h := inner (I := I) (o := a.sp + word 40) (k := a.top - 40) (off := off - 40) (size := k)
      ((f.held.base f.held.read).field 40 (a.top - 40) (by omega)).1 (by omega)
    rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add, show 40 + (off - 40) = off by omega] at h
  refine ⟨o, done.pc, done.stack, done.thread, done.verdict,
    f.grow total fun x mem => (done.frame.same x (.inl mem)).trans (f1.same x mem), total,
    ⟨(done.field 152 8 (by decide) (by decide)).trans index1.1,
      (done.field 136 8 (by decide) (by decide)).trans ((get 136 8 (by decide)).trans length)⟩,
    ⟨done.object.1, done.object.2.2.1, done.object.2.2.2.1, ?_⟩, done.held, done.marked, ?_⟩
  · have gap : DisjointRead o 72 (a.sp + word 208) 48 := fun i hi =>
      done.object.2.2.2.2 _ ((area 208 48 (by decide) (by omega)).2 i hi)
    exact gap.flip
  rintro off (rfl | above) fits
  · rw [show a.sp + word 0 = a.sp from BitVec.add_zero _, done.outer]
    simpa [word] using slot 0 fits
  exact (done.frame.read (area off 8 above fits)).trans (slot off fits)

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
