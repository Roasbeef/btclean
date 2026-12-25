import BtcLean.Impl.ISA.X86.GoMakes
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.GoStores
import BtcLean.Impl.ISA.X86.PayToHashPop
import BtcLean.Impl.ISA.StackImages

/-!
  # The parts of btcd's EQUAL opcode on x86-64

  Checked claims:
  * The opcode asks for the two top items and compares their lengths. It asks
    for a comparison of the bytes only if the lengths are equal.
  * It pushes a new byte one for a true answer and the nil slice for a false
    one.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Equal

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.OpCheckSig (Items)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64OpcodeEqualBase

/-- The place of the write barrier flag. -/
theorem barrier : here + 8672912#64 = btcdAMD64Barrier := by decide

/-- The frame of the routine and its argument slots. -/
abbrev layout : Layout := ⟨112, 40⟩

/-- The words of the frame at the first pop: the address of the stack, the
engine and the return address. -/
abbrev opened (vm link : Word) : Fields :=
  [(96, 8, vm + 288), (152, 8, vm), (112, 8, link)]

/-- The words of the frame after the first pop. -/
abbrev saved (ptr vm link : Word) (len : Nat) : Fields :=
  [(88, 8, ptr), (64, 8, word len), (152, 8, vm), (112, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link vm ptr src room size main obj : Word}
  {depth cost len n cap : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {rs : List (Word × Nat)} {bit : Bool}

/-- The opcode asks for the top item. -/
theorem enter (h : Kept p H layout sp g depth I start first [(112, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 112) g s) (at_ : s.regs 6 = vm)
    (engine : UserSpan p.readable vm 1) :
    CheckedArrives p s fun u => ∃ m, Kept p H layout sp g depth I start first (opened vm link) 0
        m ∧
      Enters btcdAMD64NipNBase (here + 47) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 112 104 [(112, 8, link)]
  simp only [at_]
  go_put user code k text 152 8 (vm) rfl
  go_step text run [at_]
  refine ⟨engine, ?_⟩
  go_put user code k text 96 8 (vm + 288) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The opcode saves the top item and asks for the next one. -/
theorem next (h : Kept p H layout sp g depth I start first (opened vm link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 47) sp g s) (r0 : s.regs 0 = ptr)
    (r3 : s.regs 3 = word len) (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved ptr vm link len) cost m ∧
      Enters btcdAMD64NipNBase (here + 79) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (by decide)]
  go_step text run [r3]
  go_put user code k text 64 8 (word len) rfl
  go_step text run [r0]
  go_put user code k text 88 8 (ptr) rfl
  go_step text run [known% k 96 8 (vm + 288)]
  have known := k.get user 96 8 (by decide)
  go_forget k (saved ptr vm link len)
  exact ⟨known, k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- Items of different lengths differ. -/
theorem differ (h : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (run : Runs (here + 79) sp g s) (r3 : s.regs 3 = size) (r7 : s.regs 7 = 0)
    (other : size ≠ word len) :
    CheckedArrives p s fun u => Runs (here + 118) sp g u ∧ (u.regs 0).truncate 8 = 0#8 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 118 run [r7]
  rw [ite_eq_right (by decide)]
  go_step text 118 run [r3, known% k 64 8 (word len)]
  refine ⟨k.get user 64 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa [sub_eq_zero] using other)]
  go_step text 118 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl⟩

/-- For items of the same length the opcode compares the bytes. -/
theorem compare (h : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 79) sp g s) (r0 : s.regs 0 = src) (r3 : s.regs 3 = word len)
    (r7 : s.regs 7 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64MemEqualBase (here + 118) sp g s.mem u ∧
      u.regs 0 = ptr ∧ u.regs 3 = src ∧ u.regs 1 = word len := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (by decide)]
  go_step text run [r3, known% k 64 8 (word len)]
  refine ⟨k.get user 64 8 (by decide), ?_⟩
  rw [ite_eq_left (by simp)]
  go_step text run [r0, known% k 88 8 (ptr)]
  exact ⟨k.get user 88 8 (by decide), k.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- For a true answer the opcode allocates one byte. -/
theorem truth (h : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 118) sp g s) (answer : (s.regs 0).truncate 8 = 1#8) :
    CheckedArrives p s fun u => Enters btcdAMD64NewObjectBase (here + 142) sp g s.mem u ∧
      u.regs 0 = GoType.one.base := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [answer]
  rw [ite_eq_left (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2373024#64 = GoType.one.base by decide⟩

/-- For a false answer the opcode takes the nil slice. -/
theorem falsity (h : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual))
    (run : Runs (here + 118) sp g s) (answer : (s.regs 0).truncate 8 = 0#8) :
    CheckedArrives p s fun u => Runs (here + 153) sp g u ∧ u.regs 0 = 0 ∧ u.regs 1 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 153 run [answer]
  rw [ite_eq_right (by decide)]
  go_step text 153 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl, rfl⟩

/-- The opcode stores the byte one in the new object. -/
theorem mark (h : Kept p H layout sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (run : Runs (here + 142) sp g s)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 0) 1 s.mem)
    (new : New p H (s.regs 0) 1 first s.mem) :
    CheckedArrives p s fun u => Runs (here + 153) sp g u ∧ u.regs 0 = 1 ∧
      u.regs 1 = s.regs 0 ∧ Stored (s.regs 0) [1] u.mem ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I (s.regs 0) 1 u.mem ∧
      Kept p H layout sp g depth I start first (saved ptr vm link len) cost u.mem := by
  have ex := code.1
  have k := h
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  refine k.extend user code own new.free (out := []) (fun i hi => absurd hi (Nat.not_lt_zero i))
    [1] rfl (BitVec.add_zero _).symm (fun i hi => ?_) le_rfl (by decide)
    fun m k text own stored => ?_
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact show (((1 : BitVec 8).zeroExtend 64 : Word) >>> (8 * 0)).truncate 8 =
      (1 : UInt8).toBitVec by decide
  go_step text 153 run []
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl, rfl, stored, own, k⟩

/-- The opcode stores the header of the answer in the free slot, lengthens the
stack and returns nil. -/
theorem append
    (b : Stage p H layout rs sp g depth I start first (saved ptr vm link len) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqual)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (tables : Opcodes p I start)
    (run : Runs (here + 153) sp g s) (r0 : s.regs 0 = size) (r1 : s.regs 1 = obj)
    (items : Items p H ⟨sp, depth, layout.top⟩ I s.mem vm main n cap)
    (count : readLE s.mem (vm + 296) 8 = word n)
    (mine : (vm + 296, 8) ∈ rs ∧ (main + word (24 * n), 24) ∈ rs) :
    CheckedArrives p s fun u => Runs link (sp + word 120) g u ∧ u.regs 0 = 0 ∧ u.regs 3 = 0 ∧
      Stage p H layout rs sp g depth I start first [] cost u.mem ∧
      readLE u.mem (vm + 296) 8 = word (n + 1) ∧
      SliceAt u.mem (main + word (24 * n)) obj size size := by
  have ex := code.1
  have text := code.now b.kept.frame
  dsimp only at text ex
  have next := next_length n
  have engine : readLE s.mem (sp + 152) 8 = vm := b.kept.holds (152, 8, vm) (by field_mem)
  refine from_pc run.pc ?_
  go_step text run [engine, items.table.2, items.limit.2, count, next]
  refine ⟨b.kept.get user 152 8 (by decide), user.read items.limit.1.1, user.read items.count.read,
    user.read items.table.1.1, ?_⟩
  rw [ite_eq_left (by simpa using slot_fits items)]
  go_step text run [r0, r1]
  refine b.store user code items.count mine.1 0 8 (BitVec.add_zero _).symm (by decide)
    fun m1 eq1 b e1 text => ?_
  have slot := items.slot.after e1.grown
  go_step text run [top_slot n, ← BitVec.add_assoc, r0, r1]
  refine b.store user code slot mine.2 8 8 rfl (by decide) fun m2 eq2 b e2 text => ?_
  go_step text run [top_slot n, ← BitVec.add_assoc, r0, r1]
  refine b.store user code (slot.after e2.grown) mine.2 16 8 rfl (by decide)
    fun m3 eq3 b e3 text => ?_
  have quiet : readLE m3 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [top_slot n, ← BitVec.add_assoc, r1]
  refine b.store user code (slot.after (e2.trans e3).grown) mine.2 0 8 (BitVec.add_zero _).symm
    (by decide) fun m4 eq4 b e4 text => ?_
  have held : readLE m4 (sp + 112#64) 8 = link := b.kept.holds (112, 8, link) (by field_mem)
  go_step text run [held]
  refine ⟨b.kept.get user 104 8 (by decide), b.kept.get user 112 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_⟩
  have still := ((e2.trans e3).trans e4).read (items.count.after e1.grown).safe
    (.single items.apart.flip)
  exact ⟨still.trans (by rw [eq1]; exact Scan.read_eight _ _ _), header_stored eq2 eq3 eq4⟩

end BtcLean.Impl.ISA.X86.PayToHash.Equal
