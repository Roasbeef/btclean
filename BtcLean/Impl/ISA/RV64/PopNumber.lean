import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.RV64.ExecutePopTop
import BtcLean.Impl.ISA.RV64.MultisigSeat
import BtcLean.Impl.ISA.RV64.ScriptNumber

/-!
  # The RV64 stack pop of a number

  btcd's PopInt takes the top item off a stack with nipN and gives it to
  MakeScriptNum with the limit of four bytes. The proof uses this call for the
  two counts of CHECKMULTISIG.

  Checked claims:
  * PopInt returns the Script number of the top item and no error.
  * The stack is one item shorter.
  * The writes stay in the frames, in one argument slot of the caller and in
    the depth word.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptNumber

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp data : Word}

set_option hygiene false in
/-- Start a block at the given offset of PopInt. The numbers are the start
and the length of the region that the block decodes. -/
macro "pop_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64StackPopInt $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

/-- PopInt opens its frame and asks nipN for the top item. -/
theorem openPop (image : Mapped btcdRV64StackPopIntBase btcdRV64StackPopInt m)
    (run : TextAccess p btcdRV64StackPopIntBase btcdRV64StackPopInt.size)
    (stack : r 2 = sp + 48) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 48).toNat)
    (write : Span p.writable sp 64) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64StackPopIntBase, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64StackPopIntBase + 38 ∧ t.regs 2 = sp ∧
        t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = 0 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) := by
  rw [show btcdRV64StackPopIntBase = btcdRV64StackPopIntBase + BitVec.ofNat 64 0 from rfl]
  pop_piece 0 38
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex read write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, by simp [puts]⟩

/-- The item goes to MakeScriptNum with the limit of four bytes. -/
theorem askNumber {pops flag : Word} (image : Mapped btcdRV64StackPopIntBase btcdRV64StackPopInt m)
    (run : TextAccess p btcdRV64StackPopIntBase btcdRV64StackPopInt.size)
    (stack : r 2 = sp) (fine : r 13 = 0) (self : readLE m (sp + 56) 8 = pops)
    (read : Span p.readable sp 64) (align : sp.toNat % 8 = 0)
    (allow : p.readable (pops + 24)) (minimal : readLE m (pops + 24) 1 = flag) :
    CheckedArrives p ⟨btcdRV64StackPopIntBase + 38, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeScriptNumBase ∧ t.regs 1 = btcdRV64StackPopIntBase + 68 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
        t.regs 13 = flag ∧ t.regs 14 = 4 ∧ t.mem = m) := by
  pop_piece 38 30
  rw [fine, ite_eq_left (by decide)]
  rv_block mapped
  simp only [stack, self]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), byte_access allow, ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, minimal, rfl, rfl⟩

/-- PopInt returns the number and the error of MakeScriptNum. -/
theorem leavePop {ra : Word} (image : Mapped btcdRV64StackPopIntBase btcdRV64StackPopInt m)
    (run : TextAccess p btcdRV64StackPopIntBase btcdRV64StackPopInt.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (read : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64StackPopIntBase + 68, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧
        t.regs 11 = r 11 ∧ t.mem = m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64StackPopIntBase
      btcdRV64StackPopInt.size) := Need.some.mpr run
  rv_block image
  rw [stack, link]
  exact ⟨read, even, rfl, trivial⟩

/-- The code of PopInt and of the routines that it calls. -/
def popTexts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64StackPopIntBase, btcdRV64StackPopInt), (btcdRV64NipNBase, btcdRV64NipN),
    (btcdRV64MakeScriptNumBase, btcdRV64MakeScriptNum)]

/-- The ranges that PopInt writes: the frames of three routines, an argument slot of its caller
and the depth of the stack. -/
def popWrites (low pops : Word) : List (Word × Nat) :=
  [(low, 184), (low + 192, 8), (pops + 8, 8)]

/-- PopInt takes the top item off the stack and returns its number. -/
theorem popInt_run {low pops main value cap : Word} {d : Nat} {bytes : List UInt8}
    (images : ∀ t ∈ popTexts, TextAccess p t.1 t.2.size ∧ Mapped t.1 t.2 m)
    (stack : r 2 = low + 184) (even : r 1 &&& ~~~1 = r 1) (arg : r 10 = pops)
    (guard : DataAccess p.readable (r 27 + 16) 8) (spare : Clear (popWrites low pops) (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < low.toNat)
    (read : Span p.readable low 200) (write : Span p.writable low 200) (align : low.toNat % 8 = 0)
    (header : Span p.readable pops 32) (lined : pops.toNat % 8 = 0)
    (update : DataAccess p.writable (pops + 8) 8) (apart : DisjointRead low 200 pops 32)
    (lax : readLE m (pops + 24) 1 = 0) (bound : d + 1 ≤ 2 ^ 31)
    (base : readLE m pops 8 = main) (depth : readLE m (pops + 8) 8 = word (d + 1))
    (elem : SliceAt m (StackPush.slot main d) value (word bytes.length) cap)
    (row : Span p.readable (StackPush.slot main d) 24)
    (even8 : (StackPush.slot main d).toNat % 8 = 0)
    (rowOff : Clear (popWrites low pops) (StackPush.slot main d) 24)
    (few : bytes.length ≤ 4)
    (item : Span p.readable value bytes.length ∧
      Clear (popWrites low pops) value bytes.length ∧ Deletion.Stored value bytes m) :
    RunToRet (some p) ⟨btcdRV64StackPopIntBase, r, m⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 2 = low + 184 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = BitVec.ofInt 64 (decode bytes) ∧ t.regs 11 = 0 ∧
        Changes (popWrites low pops) m t.mem ∧ readLE t.mem (pops + 8) 8 = word d) := by
  obtain ⟨popEx, pop⟩ := images _ (.head _)
  obtain ⟨nipEx, nip⟩ := images _ (.tail _ (.head _))
  obtain ⟨numEx, num⟩ := images _ (.tail _ (.tail _ (.head _)))
  have fits := write.1
  have at_ (k : Nat) (lt : k ≤ 192) : (low + BitVec.ofNat 64 k).toNat = low.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have line (k : Nat) (lt : k ≤ 192) (even : k % 8 = 0) :
      (low + BitVec.ofNat 64 k).toNat % 8 = 0 := by rw [at_ k lt]; omega
  have codeClear {b : Word} {k : Nat} (ex : TextAccess p b k) : Clear (popWrites low pops) b k := by
    intro x mem
    have whole := Deletion.codeApart write ex.2
    rcases List.mem_cons.mp mem with rfl | mem
    · simpa using whole.storeField 0 184 (by decide)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact whole.storeField 192 8 (by decide)
    obtain rfl := List.mem_singleton.mp mem
    exact Deletion.codeApart update.2 ex.2
  have clear {off n : Nat} (h : off + n ≤ 32) :
      Clear [(low, 184), (low + 192, 8)] (pops + BitVec.ofNat 64 off) n := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · simpa using (apart.storeField 0 184 (by decide)).field off n h
    obtain rfl := List.mem_singleton.mp mem
    exact (apart.storeField 192 8 (by decide)).field off n h
  have clear' {off n : Nat} (h : off + n ≤ 32) (gap : off + n ≤ 8 ∨ 16 ≤ off) :
      Clear (popWrites low pops) (pops + BitVec.ofNat 64 off) n := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact clear h _ (.head _)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact clear h _ (.tail _ (.head _))
    obtain rfl := List.mem_singleton.mp mem
    exact Segwit.gap_disjoint (b := 8) (k := 8) (by omega) (by decide) (by omega)
  have wide {out heap : Memory} (h : Changes [(low, 184), (low + 192, 8)] out heap) :
      Changes (popWrites low pops) out heap := h.mono (by simp [popWrites])
  have base0 {heap : Memory} (h : Changes (popWrites low pops) m heap) :
      readLE heap pops 8 = main := by
    have := h.read (clear' (off := 0) (n := 8) (by decide) (.inl (by decide)))
    simpa [base] using this
  -- The prologue.
  obtain ⟨⟨_, r1, m1⟩, path1, pc1, link1, top1, g1, ptr1, zero1, mem1⟩ :=
    openPop (r := r) (sp := low + BitVec.ofNat 64 136) pop popEx
      (by rw [stack, BitVec.add_assoc]; rfl) guard
      (by
        rw [BitVec.add_assoc]
        change _ < (low + BitVec.ofNat 64 184).toNat
        rw [at_ 184 (by decide)]
        omega)
      (write.field 136 64 (by decide)) (line 136 (by decide) rfl)
  dsimp only at pc1 link1 top1 g1 ptr1 zero1 mem1
  subst pc1
  have only1 : Changes [(low, 184), (low + 192, 8)] m m1 := by
    rw [mem1]
    refine ((Changes.store (off := 136) (width := 8) (.head _) (by decide) ?_ _ _).trans
      (.store (off := 136) (width := 8) (.head _) (by decide) ?_ _ _)).trans
      (.store (off := 0) (width := 8) (.tail _ (.head _)) (by decide) ?_ _ _) <;>
      simp [BitVec.add_assoc, word]
  have step1 := wide only1
  have depth1 : readLE m1 (pops + 8) 8 = word (d + 1) :=
    (only1.read (clear (off := 8) (n := 8) (by decide))).trans depth
  have self1 : readLE m1 (low + BitVec.ofNat 64 136 + 56) 8 = pops := by
    rw [mem1, ← arg]
    exact Segwit.puts_new (off := 56) rfl
  have link1' : readLE m1 (low + BitVec.ofNat 64 136) 8 = r 1 := by
    rw [mem1]
    simpa [word] using Segwit.puts_new (m := m) (sp := low + BitVec.ofNat 64 136) (off := 0)
      (l := [(0, 8, r 1), (0, 8, r 1), (56, 8, r 10)]) rfl
  have keepRow {heap : Memory} (h : Changes (popWrites low pops) m heap) :
      SliceAt heap (StackPush.slot main d) value (word bytes.length) cap :=
    ⟨(h.read (rowOff.field 0 8 (by decide))).trans elem.1,
      (h.read (rowOff.field 8 8 (by decide))).trans elem.2.1,
      (h.read (rowOff.field 16 8 (by decide))).trans elem.2.2⟩
  -- nipN returns the item.
  obtain ⟨_, ⟨_, r2, m2⟩, path2, ret2, last2, pc2, top2, g2, mem2, ptr2, len2, cap2, nil2, -⟩ :=
    Execute.nipTop (r := r1) (sp := low) (vm := pops) bound (step1.mapped (codeClear nipEx) nip)
    nipEx
    (by simpa using (Deletion.codeApart write nipEx.2).storeField 0 136 (by decide))
    (by simpa using write.field 0 136 (by decide)) align
    ⟨align, by simpa using read.field 0 8 (by decide)⟩ top1 (by rw [g1]; exact guard)
    (by
      rw [g1, step1.read spare]
      have := at_ 128 (by decide)
      change (low + 128).toNat = _ at this
      omega)
    (by simpa using header.field 0 24 (by decide)) lined update row even8
    (by simpa using (apart.storeField 0 136 (by decide)).field 0 24 (by decide))
    (by
      have far : DisjointRead low 184 (StackPush.slot main d) 24 := rowOff _ (.head _)
      simpa using far.storeField 0 136 (by decide)) (ptr1.trans arg) zero1
    (by rw [link1]; decide) (base0 step1) depth1 (keepRow step1)
  dsimp only at pc2 top2 g2 mem2 ptr2 len2 cap2 nil2
  rw [link1] at pc2 mem2
  subst pc2
  have step2 : Changes (popWrites low pops) m m2 := by
    refine step1.trans ?_
    rw [mem2]
    exact (Changes.store (off := 0) (.head _) (by decide) (by simp) _ _).trans
      (.store (off := 0) (.tail _ (.tail _ (.head _))) (by decide) (by simp) _ _)
  have own {x n : Nat} (h : 136 + x + n ≤ 200) :
      readLE m2 (low + BitVec.ofNat 64 136 + BitVec.ofNat 64 x) n =
        readLE m1 (low + BitVec.ofNat 64 136 + BitVec.ofNat 64 x) n := by
    have far : DisjointRead (pops + 8) 8 (low + BitVec.ofNat 64 136 + BitVec.ofNat 64 x) n := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (apart.flip.storeField 8 8 (by decide)).field _ _ h
    rw [mem2, Execute.nippedAt, far.read_store, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (Segwit.gap_disjoint (b := 0) (by omega) (by decide) (by omega)).read_store _ _
  -- The item goes to the number parser.
  obtain ⟨⟨_, r3, m3⟩, path3, pc3, link3, top3, g3, ptr3, len3, flag3, four3, mem3⟩ :=
    askNumber (r := r2) (sp := low + BitVec.ofNat 64 136) (pops := pops) (flag := 0)
      (step2.mapped (codeClear popEx) pop) popEx (top2.trans top1) nil2
      ((own (x := 56) (n := 8) (by decide)).trans self1) (read.field 136 64 (by decide))
      (line 136 (by decide) rfl) (header.2 24 (by decide))
      ((step2.read (clear' (off := 24) (n := 1) (by decide) (.inr (by decide)))).trans lax)
  dsimp only at pc3 link3 top3 g3 ptr3 len3 flag3 four3 mem3
  subst pc3 mem3
  have g3' : r3 27 = r 27 := g3.trans (g2.trans g1)
  have ptr3' : r3 10 = value := ptr3.trans ptr2
  obtain ⟨_, ⟨_, r4, m4⟩, path4, ret4, last4, pc4, top4, g4, val4, nil4, mem4⟩ :=
    makeNumber_run (r := r3) (sp := low + BitVec.ofNat 64 88) (bytes := bytes)
      (step2.mapped (codeClear numEx) num) numEx (by rw [top3, BitVec.add_assoc]; rfl)
      (by rw [link3]; decide) (by rw [g3']; exact guard)
      (by
        rw [g3', step2.read spare, BitVec.add_assoc]
        change _ < (low + BitVec.ofNat 64 136).toNat
        rw [at_ 136 (by decide)]
        omega)
      (read.field 88 64 (by decide)) (write.field 88 64 (by decide)) (line 88 (by decide) rfl)
      (fun i lt => by
        rw [ptr3']
        refine ⟨item.1.2 i lt, (step2.byte item.2.1 lt).trans (item.2.2 i lt), ?_⟩
        have far : DisjointRead low 184 value bytes.length := item.2.1 _ (.head _)
        exact far.storeField 88 64 (by decide) i lt)
      (len3.trans len2) few four3 (by rw [flag3]; decide)
  dsimp only at pc4 top4 g4 val4 nil4 mem4
  rw [link3] at pc4 mem4
  subst pc4
  have only4 : Changes [(low, 184), (low + 192, 8)] m3 m4 := by
    rw [mem4]
    refine ((Changes.store (off := 88) (width := 8) (.head _) (by decide) ?_ _ _).trans
      (.store (off := 88) (width := 8) (.head _) (by decide) ?_ _ _)).trans
      (.store (off := 144) (width := 8) (.head _) (by decide) ?_ _ _) <;>
      simp [BitVec.add_assoc, word]
  have step4 := step2.trans (wide only4)
  have home : readLE m4 (low + BitVec.ofNat 64 136) 8 = r 1 := by
    have : low + BitVec.ofNat 64 136 = low + BitVec.ofNat 64 88 + word 48 := by
      rw [BitVec.add_assoc]; rfl
    rw [this, mem4, Segwit.puts_old (by rfl), ← this]
    have := own (x := 0) (n := 8) (by decide)
    simp only [BitVec.add_zero] at this link1' ⊢
    exact this.trans link1'
  obtain ⟨before, ⟨_, r5, m5⟩, path5, ret5, last5, pc5, top5, g5, val5, nil5, mem5⟩ :=
    leavePop (r := r4) (sp := low + BitVec.ofNat 64 136) (step4.mapped (codeClear popEx) pop) popEx
      (by rw [top4, BitVec.add_assoc]; rfl) home even
      ⟨line 136 (by decide) rfl, read.field 136 8 (by decide)⟩
  dsimp only at pc5 top5 g5 val5 nil5 mem5
  subst mem5
  refine ⟨before, _, ((((path1.trans (path2.tail last2)).trans path3).trans
    (path4.tail last4)).trans path5), ret5, last5, pc5, ?_, g5.trans (g4.trans g3'),
    val5.trans val4, nil5.trans nil4, step4, ?_⟩
  · exact top5.trans (by rw [BitVec.add_assoc]; rfl)
  · refine (only4.read (clear (off := 8) (n := 8) (by decide))).trans ?_
    rw [mem2]
    exact Scan.read_eight _ _ _

end BtcLean.Impl.ISA.RV64.ScriptNumber
