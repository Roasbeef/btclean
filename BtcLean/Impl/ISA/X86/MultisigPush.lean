import BtcLean.Impl.ISA.X86.MultisigWalked
import BtcLean.Impl.ISA.X86.OpCheckSigAnswer

/-!
  # The end of btcd's x86-64 opcodeCheckMultiSig

  The opcode pushes a byte array on the main stack. For a true answer it
  allocates one byte and stores one. For a false answer it takes the nil slice.

  Checked claims:
  * Both answers reach the append with the new item in registers.
  * The append stores the length of the stack and the slice header of the item,
    and it returns a nil error.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.Spend (flagWord flagWord_loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items flagWord_failure)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g vm link main ptr size : Word}
  {depth n cap cost left : Nat} {c : Call} {t : Taken} {start first : Memory} {s : State}
  {rs : List (Word × Nat)} {l : Fields} {flags : Script.Flags}

/-- For a true answer the opcode allocates one byte. -/
theorem askOne (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 3784) sp g s) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64NewObjectBase (here + 3796) sp g s.mem u ∧ u.regs 0 = GoType.one.base := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2361536#64 = GoType.one.base by decide⟩

/-- The opcode stores the byte one in the new object. -/
theorem storeOne (h : Kept p H layout sp g depth I start first l cost s.mem)
    (engine : (632, 8, vm) ∈ l) (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (user : Canonical p) (run : Runs (here + 3796) sp g s)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 0) 1 s.mem)
    (new : New p H (s.regs 0) 1 first s.mem) :
    CheckedArrives p s fun u => (Runs (here + 3815) sp g u ∧ u.regs 0 = vm ∧ u.regs 1 = 1 ∧
        u.regs 2 = s.regs 0) ∧ Stored (s.regs 0) [1] u.mem ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 0) 1 u.mem ∧
      Kept p H layout sp g depth I start first l cost u.mem := by
  have ex := code.1
  have k := h
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine k.extend user code own new.free (out := []) (fun i hi => absurd hi (Nat.not_lt_zero i))
    [1] rfl (add_zero_word _).symm (fun i hi => ?_) le_rfl (by decide)
    fun m k text own stored => ?_
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact show (((1 : BitVec 8).zeroExtend 64 : Word) >>> (8 * 0)).truncate 8 =
      (1 : UInt8).toBitVec by decide
  have held : readLE m (sp + 632) 8 = vm := k.holds (632, 8, vm) engine
  go_step text 3815 run [held]
  exact ⟨k.get user 632 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, rfl⟩, stored, own, k⟩

/-- For a false answer the opcode takes the nil slice. The policy flag that
forbids a failed check of a filled signature is off. -/
theorem takeNil (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (run : Runs (here + 3757) sp g s)
    (r0 : s.regs 0 = vm) (r1 : s.regs 1 = word left) (some' : left ≠ 0) (small : left < 2 ^ 63)
    (flagsAt : UserSpan p.readable vm 4 ∧ readLE s.mem vm 4 = flagWord flags) :
    CheckedArrives p s fun u => (Runs (here + 3815) sp g u ∧ u.regs 0 = vm ∧ u.regs 1 = 0 ∧
      u.regs 2 = 0) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, flagsAt.2]
  refine ⟨flagsAt.1, ?_⟩
  rw [flagWord_loaded, flagWord_failure, ite_eq_left (by decide)]
  go_step text run [r1]
  rw [ite_eq_right (by rw [word_signed small]; simpa using some')]
  go_step text 3815 run [r0]
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, r0, rfl, rfl⟩, rfl⟩

/-- The opcode stores a slice header with equal length and capacity in the free
slot, lengthens the stack and returns nil. -/
theorem append (b : Stage p H layout rs sp g depth I start first l cost s.mem)
    (known : (592, 8, link) ∈ l) (code : Linked p I start (here, btcdAMD64OpCheckMultiSig))
    (user : Canonical p) (canonical : link.toNat < 2 ^ 47)
    (flag : Span (fun x => p.readable x ∧ I x) btcdAMD64Barrier 4 ∧
      readLE start btcdAMD64Barrier 4 = 0)
    (run : Runs (here + 3815) sp g s) (r0 : s.regs 0 = vm) (r1 : s.regs 1 = size)
    (r2 : s.regs 2 = ptr) (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem vm main n cap)
    (count : readLE s.mem (vm + 296) 8 = word n)
    (mine : (vm + 296, 8) ∈ rs ∧ (main + word (24 * n), 24) ∈ rs) :
    CheckedArrives p s fun u => (Runs link (sp + word 600) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0) ∧
      Stage p H layout rs sp g depth I start first [] cost u.mem ∧
      GoEffect p writerAssert H sp [(vm + 296, 8), (main + word (24 * n), 24)] 0 s.mem u.mem ∧
      readLE u.mem (vm + 296) 8 = word (n + 1) ∧
      SliceAt u.mem (main + word (24 * n)) ptr size size := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0, items.table.2, items.limit.2, count, word_succ]
  refine ⟨user.read items.limit.1.1, user.read items.count.read, user.read items.table.1.1, ?_⟩
  have room := items.room
  have small := items.small
  rw [ite_eq_left (by
    rw [word_nat (n := cap) (by omega), word_nat (n := n + 1) (by omega)]
    simpa using (show n + 1 ≤ cap by omega))]
  go_step text run [r0, r1]
  refine b.store user code items.count mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have slot := items.slot.after e1.grown
  go_step text run [top_slot n, ← BitVec.add_assoc, r1, r2]
  refine b.store user code slot mine.2 8 8 rfl (by decide) fun m2 eq2 b e2 text => ?_
  go_step text run [top_slot n, ← BitVec.add_assoc, r1, r2]
  refine b.store user code (slot.after e2.grown) mine.2 16 8 rfl (by decide)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 (here + 8661424#64) 4 = 0 :=
    barrier_at ▸ (b.kept.frame.read (flag.1.mono fun _ h => h.2)).trans flag.2
  go_step text run [quiet]
  refine ⟨barrier_at ▸ user.read (flag.1.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_slot n, ← BitVec.add_assoc, r2]
  refine b.store user code (slot.after (e2.trans e3).grown) mine.2 0 8 (BitVec.add_zero _).symm
    (by decide) fun m4 eq4 b e4 text => ?_
  have held : readLE m4 (sp + 592#64) 8 = link := b.kept.holds (592, 8, link) known
  go_step text run [held]
  refine ⟨b.kept.get user 584 8 (by decide), b.kept.get user 592 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_, ?_, row_slice eq2 eq3 eq4⟩
  · have wide := ((e2.trans e3).trans e4).mono (qs := [(vm + 296, 8), (main + word (24 * n), 24)])
      fun q mem => ⟨q, .tail _ mem, .refl q⟩
    exact (e1.mono fun q mem => ⟨q, List.mem_append_left [(main + word (24 * n), 24)] mem,
      .refl q⟩).trans wide
  have still := ((e2.trans e3).trans e4).read (items.count.after e1.grown).safe
    (.single items.apart.flip)
  exact still.trans (by rw [eq1]; exact Scan.read_eight _ _ _)

end BtcLean.Impl.ISA.X86.Multisig
