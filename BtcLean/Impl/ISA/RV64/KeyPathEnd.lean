import BtcLean.Impl.ISA.RV64.KeyPathLeave
import BtcLean.Impl.ISA.RV64.ProgramCall
import BtcLean.Impl.ISA.RV64.ScriptHashFinal

/-!
  # From verifyWitnessProgram to the caller of Execute on RV64

  Checked claims:
  * After an error of verifyWitnessProgram for the last script, Execute returns
    an error.
  * After a nil error, Execute returns nil if the engine has the Taproot mark.
  * All inputs keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack (follow front)
open BtcLean.Impl.ISA.RV64.ScriptHash (Tools exitRun lastCheck)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (programDone)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m heap : Memory}
  {old g vm pair main ra data cap o : Word} {bytes : List UInt8} {depth : Nat} {s : State}

/-- The state when Execute returns to its caller. -/
def Leaves (I : Word → Prop) (m : Memory) (old g ra : Word) (nil : Prop) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = old + 200 ∧ t.regs 27 = g ∧ (t.regs 10 = 0 ↔ nil) ∧
    ∀ x, I x → t.mem x = m x

/-- Changes to the engine and the stack keep the premises of the loop. -/
theorem worldTouched (w : World p H I m old g vm pair main depth)
    (script : ParseInput p I m old g data cap bytes)
    (same : ∀ x, StackArea.Off ⟨base old, depth, 392⟩ x → 440 ≤ (x - vm).toNat →
      heap x = m x) :
    GoFrame p H ⟨base old, depth, 392⟩ g I m heap ∧
      World p H I heap old g vm pair main depth := by
  obtain ⟨frame, grown⟩ := w.frame.quiet
    (fun x mine => same x (w.frame.held.records x mine) (w.engine.records mine))
    fun x mem => same x (w.frame.off x mem) (w.engine.apart x mem)
  exact ⟨frame, w.after frame grown script⟩

/-- The words of Step's frame that its callers read. -/
theorem savedAccess (w : World p H I m old g vm pair main depth) (off : Nat)
    (fits : off + 8 ≤ 296) (even : off % 8 = 0) :
    DataAccess p.readable (base old + word off) 8 := w.frame.load (by dsimp only; omega) even

/-- A run to a return is a checked run to the state after the return. -/
theorem returned {P : State → Prop} (h : RunToRet (some p) s P) : CheckedArrives p s P := by
  obtain ⟨_, u, path, -, last, req⟩ := h
  exact ⟨u, path.tail last, req⟩

/-- An error of verifyWitnessProgram is an error of Execute. -/
theorem rejectEnd (w : World p H I s.mem old g vm pair main depth) (tools : Tools p I s.mem)
    (calls : SavedCalls s.mem (base old) vm ra) (even : ra &&& ~~~1 = ra)
    (pc : s.pc = btcdRV64EngineStepBase + 768) (top : s.regs 2 = base old)
    (thread : s.regs 27 = g) (fail : s.regs 10 ≠ 0) :
    CheckedArrives p s (Leaves I s.mem old g ra False) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at w tools calls pc top thread fail
  subst pc
  obtain ⟨c0, c256, -, c280, -⟩ := calls
  have a0 := savedAccess w 0 (by decide) (by decide)
  simp only [show base old + word 0 = base old from BitVec.add_zero _] at a0
  have images := w.env.images
  obtain ⟨_, ⟨_, r1, _⟩, path1, -, last1, pc1, sp1, g1, mem1, tag1⟩ :=
    stepReject tools.step.2.2 tools.step.1 fail top (by simpa using c0) (by decide) a0
  dsimp only at pc1 sp1 g1 mem1 tag1
  have mem1 := mem1.symm
  subst pc1 mem1
  obtain ⟨_, ⟨_, r2, _⟩, path2, -, last2, pc2, sp2, g2, mem2, tag2⟩ :=
    loopReject images.loop.1 images.loop.2.1 (by rw [tag1]; exact fail) sp1 c256 (by decide)
      (savedAccess w 256 (by decide) (by decide))
  dsimp only at pc2 sp2 g2 mem2 tag2
  have mem2 := mem2.symm
  subst pc2 mem2
  rw [BitVec.add_assoc] at sp2
  obtain ⟨_, u, path3, -, last3, pc3, sp3, g3, mem3, tag3, -⟩ :=
    leaveWrapper images.wrapper.1 images.wrapper.2.1 sp2 c280 even
      (savedAccess w 280 (by decide) (by decide))
  rw [BitVec.add_assoc, show (256 : Word) + 24 + 16 = 296 from rfl, caller] at sp3
  refine ⟨u, (path1.tail last1).trans ((path2.tail last2).trans (path3.tail last3)), pc3, sp3,
    g3.trans (g2.trans (g1.trans thread)), ?_, fun x _ => congrFun mem3 x⟩
  rw [tag3, tag2, tag1]
  exact iff_of_false fail not_false

/-- After a nil error Execute returns nil, because the engine has the Taproot
mark. -/
theorem acceptEnd (w : World p H I s.mem old g vm pair main depth) (tools : Tools p I s.mem)
    (script : ParseInput p I s.mem old g data cap bytes) (align : vm.toNat % 8 = 0)
    (calls : SavedCalls s.mem (base old) vm ra) (even : ra &&& ~~~1 = ra)
    (index : readLE s.mem (vm + 152) 8 = 2) (size : readLE s.mem (vm + 136) 8 = 2)
    (object : Span p.readable o 72 ∧ o ≠ 0 ∧ DisjointRead o 72 vm 440 ∧
      DisjointRead (base old + 208) 48 o 72)
    (held : readLE s.mem (vm + 424) 8 = o) (marked : readLE s.mem (o + 64) 1 = 1)
    (pc : s.pc = btcdRV64EngineStepBase + 768) (top : s.regs 2 = base old)
    (thread : s.regs 27 = g) (nil : s.regs 10 = 0) :
    CheckedArrives p s (Leaves I s.mem old g ra True) := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at w tools script calls index size held marked pc top thread nil
  subst pc
  have f := w.frame
  have frameRead := front (f.held.base f.held.read) (k := 296) (by dsimp only; omega)
  have frameWrite := front (f.held.base f.held.write) (k := 296) (by dsimp only; omega)
  have aligned := f.aligned
  dsimp only at aligned
  have gap : DisjointRead (base old) 296 vm 440 := fun i hi =>
    f.held.off_base (w.engine.off.2 i hi) (by dsimp only; omega)
  have outside {b : Word} {k : Nat} (span : Span I b k) : DisjointRead vm 440 b k :=
    fun i hi => w.engine.apart _ (span.2 i hi)
  refine follow (programDone tools.step.2.2 tools.step.1 frameRead aligned top nil calls.2.2.1) ?_
  rintro ⟨_, r1, _⟩ ⟨pc1, sp1, g1, engine, mem1⟩
  dsimp only at pc1 sp1 g1 engine mem1
  have mem1 := mem1.symm
  subst pc1 mem1
  refine follow (stepDone tools.step.2.2 tools.step.1 (outside tools.step.2.1) w.engine.read
    w.engine.write align engine index size) ?_
  rintro ⟨_, r2, m2⟩ ⟨pc2, sp2, g2, mem2⟩
  dsimp only at pc2 sp2 g2 mem2
  subst pc2
  have one : Changes [(vm, 440)] m m2 := by
    rw [mem2]
    exact .store (List.mem_singleton_self _) (off := 168) (by decide) rfl _ _
  obtain ⟨frame2, w2⟩ := worldTouched w script fun x _ far => one x fun q mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact far
  have keep2 {b : Word} {k : Nat} (away : DisjointRead vm 440 b k) :
      readLE m2 b k = readLE m b k := one.read (.single away)
  have stay (off k : Nat) (fits : off + k ≤ 296) :
      readLE m2 (base old + word off) k = readLE m (base old + word off) k :=
    keep2 (gap.flip.field off k fits)
  obtain ⟨c0, c256, -, c280, c288⟩ := calls
  have a0 := savedAccess w 0 (by decide) (by decide)
  simp only [show base old + word 0 = base old from BitVec.add_zero _] at a0
  have e0 : readLE m2 (base old) 8 = btcdRV64ExecuteLoopBase + 40 := by
    simpa [word] using (stay 0 8 (by decide)).trans c0
  have images := w2.env.images
  have step2 : Mapped btcdRV64EngineStepBase btcdRV64EngineStep m2 :=
    one.mapped (.single (outside tools.step.2.1)) tools.step.2.2
  have top2 : r2 2 = base old := sp2.trans sp1
  have leave := returned (leaveStep step2 tools.step.1 top2 e0 (by decide) a0)
  refine follow leave ?_
  rintro ⟨_, r3, _⟩ ⟨pc3, sp3, g3, mem3, done3, nil3, -⟩
  dsimp only at pc3 sp3 g3 mem3 done3 nil3
  have mem3 := mem3.symm
  subst pc3 mem3
  refine follow (lastCheck images.loop.1 images.loop.2.1 frameRead aligned sp3
    ((stay 288 8 (by decide)).trans c288) done3 nil3) ?_
  rintro ⟨_, r4, _⟩ ⟨pc4, link, sp4, g4, receiver, -, mem4⟩
  dsimp only at pc4 link sp4 g4 receiver mem4
  have mem4 := mem4.symm
  subst pc4 mem4
  have thread4 : r4 27 = g := g4.trans (g3.trans (g2.trans (g1.trans thread)))
  have f2 := w2.frame
  have check : Mapped btcdRV64CheckErrorConditionBase btcdRV64CheckErrorCondition m2 :=
    one.mapped (.single (outside tools.check.2.1)) tools.check.2.2
  have area : DisjointRead (base old + word 208) 48 btcdRV64CheckErrorConditionBase
      btcdRV64CheckErrorCondition.size := fun i hi =>
    (show DisjointRead (base old) 296 _ _ from fun i hi =>
      f.held.off_base (f.off _ (tools.check.2.1.2 i hi)) (by dsimp only; omega)).flip.field
        208 48 (by decide) |>.flip i hi
  have low : (base old + word 208).toNat = (base old).toNat + 208 := by
    have := frameRead.1
    dsimp only at this
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine follow (conditionEntry (sp := base old + word 208) check tools.check.1 area
    (frameWrite.field 208 48 (by decide)) (by rw [low]; omega)
    (by rw [sp4, BitVec.add_assoc]; rfl) (by rw [thread4]; exact ⟨f2.guard.1, f2.guard.2.1⟩)
    (by
      rw [thread4, BitVec.add_assoc, show word 208 + 48 = word 256 from rfl]
      have := f2.bound
      have := w.deep
      have top_ := frameRead.1
      have : (base old + word 256).toNat = (base old).toNat + 256 := by
        dsimp only at top_
        rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      dsimp only at *
      omega)) ?_
  rintro ⟨_, r5, m5⟩ ⟨pc5, sp5, g5, a5, -, mem5⟩
  dsimp only at pc5 sp5 g5 a5 mem5
  subst pc5
  have spill : Changes [(base old, 296)] m2 m5 := by
    rw [mem5]
    exact .store (List.mem_singleton_self _) (off := 208) (by decide) (by simp [word]) _ _
  have away {b : Word} {k : Nat} (span : Span I b k) : DisjointRead (base old) 296 b k :=
    fun i hi => f.held.off_base (f.off _ (span.2 i hi)) (by dsimp only; omega)
  have field (off k : Nat) (fits : off + k ≤ 440) :
      readLE m5 (vm + word off) k = readLE m2 (vm + word off) k :=
    spill.read (.single (gap.field off k fits))
  have back : readLE m5 (base old + word 208) 8 = btcdRV64ExecuteLoopBase + 60 := by
    rw [mem5, link]
    simp [Scan.read_eight]
  have check5 := spill.mapped (.single (away tools.check.2.1)) check
  have mark5 : readLE m5 (o + 64) 1 = 1 := by
    have away5 : DisjointRead (base old + word 208) 8 (o + word 64) 1 := fun j hj => by
      exact Nat.le_trans (by decide) (object.2.2.2.field 64 1 (by decide) j hj)
    have : readLE m5 (o + word 64) 1 = readLE m2 (o + word 64) 1 := by
      rw [mem5]
      simpa [store64] using away5.read_store m2 (r4 1)
    exact this.trans ((keep2 (object.2.2.1.flip.field 64 1 (by decide))).trans marked)
  have held5 : readLE m5 (vm + 424) 8 = o := by
    refine (field 424 8 (by decide)).trans (Eq.trans ?_ held)
    rw [mem2]
    exact (DisjointRead.atOffsets vm (dst := 168) (src := 424) (by decide)).read_store _ _
  refine follow (returned (markedCheck check5 tools.check.1 (frameRead.field 208 48 (by decide))
    (by rw [low]; omega) w.engine.read align object.1 object.2.1 sp5 (a5.trans receiver)
    held5 mark5 back (by decide))) ?_
  rintro ⟨_, r6, _⟩ ⟨pc6, sp6, g6, mem6, nil6⟩
  dsimp only at pc6 sp6 g6 mem6 nil6
  have mem6 := mem6.symm
  subst pc6 mem6
  have total (x : Word) (off : StackArea.Off ⟨base old, depth, 392⟩ x)
      (far : 440 ≤ (x - vm).toNat) : m5 x = m x :=
    (spill x fun q mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact f.held.off_base off (by dsimp only; omega)).trans (one x fun q mem => by
        obtain rfl := List.mem_singleton.mp mem
        exact far)
  obtain ⟨frame5, w5⟩ := worldTouched w script total
  have keep5 (off : Nat) (fits : off + 8 ≤ 296)
      (apart : ∀ i : Fin 8, 8 ≤ (word off + BitVec.ofNat 64 i.val - word 208).toNat) :
      readLE m5 (base old + word off) 8 = readLE m (base old + word off) 8 := by
    refine Eq.trans ?_ (stay off 8 fits)
    rw [mem5, BitVec.add_zero]
    exact (DisjointRead.atOffsets (base old) apart).read_store _ _
  obtain ⟨u, path, upc, sp7, g7, mem7, tag7⟩ := returned (exitRun w5.env.images frameRead aligned
    (sp6.trans (by rw [BitVec.add_assoc]; rfl)) even
      ((keep5 256 (by decide) (by decide)).trans c256)
    ((keep5 280 (by decide) (by decide)).trans c280))
  refine ⟨u, path, upc, sp7, g7.trans (g6.trans (g5.trans thread4)),
    iff_of_true (tag7.trans nil6) trivial, fun x mine => ?_⟩
  rw [mem7]
  exact total x (f.off x mine) (w.engine.apart x mine)

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
