import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.GoSlices
import BtcLean.Impl.ISA.X86.PayToHashPop
import BtcLean.Impl.ISA.X86.PopRun

/-!
  # The parts of getStack on x86-64

  Checked claims:
  * The routine asks for an array of slice headers, one for each item.
  * One pass of the loop copies one header, from the top item downwards.
  * After the last header the routine returns the new slice.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Get

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Pop (top_slot)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64GetStackBase

/-- The frame of the routine and its argument slot. -/
abbrev layout : Layout := ⟨40, 8⟩

/-- The words of the frame: the stack, its length and the return address. -/
abbrev saved (stk link : Word) (n : Nat) : Fields :=
  [(24, 8, word n), (48, 8, stk), (40, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g link stk main dst ptr len cap : Word}
  {depth cost n i : Nat} {I : Word → Prop} {start first : Memory} {s : State} {l : Fields}
  {rs : List (Word × Nat)}

/-- The low half of a word in memory. -/
theorem read_low (m : Memory) (a : Word) :
    readLE m a 4 = BitVec.zeroExtend 64 (BitVec.truncate 32 (readLE m a 8)) := by
  simp only [readLE]
  bv_decide

/-- A small number keeps its value as a signed half. -/
theorem signed (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (word n)) = word n := by
  have value : (BitVec.truncate 32 (word n)).toNat = n := by
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, value]; omega), BitVec.toNat_setWidth, value, word,
    BitVec.toNat_ofNat]

/-- A small number keeps its value as a signed word. -/
theorem word_int (small : n < 2 ^ 63) : (word n).toInt = n := by
  have value : (word n).toNat = n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]

/-- A small number keeps its value as a signed half. -/
theorem half_int (small : n < 2 ^ 31) : (BitVec.truncate 32 (word n)).toInt = n := by
  have value : (BitVec.truncate 32 (word n)).toNat = n := by
    simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]

/-- A smaller index passes the check of the bounds. -/
theorem above (small : i + (n + 1) < 2 ^ 63) :
    (decide ((word (i + (n + 1))).toNat < (word (n + 1) + -1).toNat) ||
      word (i + (n + 1)) == word (n + 1) + -1) = false := by
  have low : word (n + 1) + -1 = word n := by
    rw [← next_length, BitVec.add_assoc]
    exact BitVec.add_zero _
  have one : (word (i + (n + 1))).toNat = i + (n + 1) := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  have two : (word n).toNat = n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rw [low, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  refine ⟨by omega, fun eq => ?_⟩
  have := congrArg BitVec.toNat eq
  omega

/-- The routine asks for the new array. -/
theorem enter (h : Kept p H layout sp g depth I start first [(40, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64GetStack)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs here (sp + word 40) g s) (r0 : s.regs 0 = stk)
    (engine : UserSpan p.readable stk 1)
    (source : Source p H ⟨sp, depth, layout.top⟩ first (stk + 8) 8)
    (count : readLE first (stk + 8) 8 = word n) (small : n < 2 ^ 31) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start first (saved stk link n) 0 m ∧
      Enters btcdAMD64MakeSliceBase (here + 52) sp g m u ∧ u.regs 0 = GoElement.bytes.base ∧
      u.regs 3 = word n ∧ u.regs 1 = word n := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 40 32 [(40, 8, link)]
  simp only [r0]
  go_put user code k text 48 8 (stk) rfl
  have size := (k.word source).trans count
  go_step text run [r0, read_low, size, low_half, signed small]
  refine ⟨engine, by simpa using (user.read source.1).field 0 4 (by decide), ?_⟩
  go_put user code k text 24 8 (word n) rfl
  go_step text run []
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2308832#64 = btcdAMD64ByteSliceTypeBase by decide, rfl, rfl⟩

/-- The place of the write barrier flag. -/
theorem barrier : here + 8691920#64 = btcdAMD64Barrier := by decide

/-- After the allocation the loop starts at the top item. -/
theorem begin (h : Kept p H layout sp g depth I start first (saved stk link n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64GetStack)) (user : Canonical p)
    (run : Runs (here + 52) sp g s) (r0 : s.regs 0 = dst) :
    CheckedArrives p s fun u => Runs (here + 77) sp g u ∧
      (u.regs 0 = dst ∧ u.regs 1 = word 0 ∧ u.regs 2 = stk ∧ u.regs 6 = word n) ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 77 run [known% k 48 8 (stk), known% k 24 8 (word n)]
  exact ⟨k.get user 48 8 (by decide), k.get user 24 8 (by decide), by dsimp only; decide, _,
    .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩,
    ⟨r0, rfl, rfl, rfl⟩, rfl⟩

/-- A store into a new object keeps the frame of the routine. -/
theorem fill (user : Canonical p) (h : Kept p H L sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (own : GoOwned p H ⟨sp, depth, L.top⟩ I o size m)
    (free : ∀ i, i < size → ¬H.live first (o + word i)) (j k : Nat) (at_ : a = o + word j)
    (fits : j + k ≤ size)
    (run : ∀ q, q = storeLE k m a v → Kept p H L sp g depth I start first l cost q →
      GoOwned p H ⟨sp, depth, L.top⟩ I o size q → Changes [(o, size)] m q →
      Mapped base code q → CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable a k ∧ CheckedArrives p ⟨pc, r, f, storeLE k m a v, fs⟩ post := by
  subst at_
  have writes : Changes [(o, size)] m (storeLE k m (o + word j) v) :=
    .store (List.mem_singleton_self _) fits rfl _ _
  have next := h.object own free writes
  exact ⟨user.write (own.write.field _ _ fits), run _ rfl next
    (own.after (own.own (C := writerAssert) (rs := [(o, size)]) (List.mem_singleton_self _)
      writes).grown) writes (text.now next.frame)⟩

/-- Three stores write a slice header. -/
theorem header_put {m1 m2 m3 m4 : Memory} {a : Word}
    (one : m2 = storeLE 8 m1 (a + 8) len) (two : m3 = storeLE 8 m2 (a + 16) cap)
    (three : m4 = storeLE 8 m3 a ptr) : SliceAt m4 a ptr len cap := by
  rw [show a = a + 0 from (BitVec.add_zero a).symm] at three
  subst one two three
  refine ⟨Scan.read_eight _ _ _, ?_, ?_⟩ <;>
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]

/-- One pass of the loop copies the header of the item `i` below the top. -/
theorem pass (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64GetStack)) (user : Canonical p)
      (tables : Opcodes p I start)
    (run : Runs (here + 77) sp g s)
    (r0 : s.regs 0 = dst) (r1 : s.regs 1 = word i) (r2 : s.regs 2 = stk)
    (r6 : s.regs 6 = word (i + (n + 1))) (small : i + (n + 1) < 2 ^ 31)
    (count : Source p H ⟨sp, depth, layout.top⟩ first (stk + 8) 8 ∧
      readLE first (stk + 8) 8 = word (i + (n + 1)))
    (table : Source p H ⟨sp, depth, layout.top⟩ first stk 8 ∧ readLE first stk 8 = main)
    (slot : Source p H ⟨sp, depth, layout.top⟩ first (main + word (24 * n)) 24)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (dst + word (24 * n)) 24 s.mem)
    (free : ∀ j, j < 24 → ¬H.live first (dst + word (24 * n) + word j)) :
    CheckedArrives p s fun u => Runs (here + 77) sp g u ∧
      (u.regs 0 = dst ∧ u.regs 1 = word (i + 1) ∧ u.regs 2 = stk ∧
        u.regs 6 = word (i + (n + 1))) ∧
      Kept p H layout sp g depth I start first l cost u.mem ∧
      Changes [(dst + word (24 * n), 24)] s.mem u.mem ∧
      SliceAt u.mem (dst + word (24 * n)) (readLE first (main + word (24 * n)) 8)
        (readLE first (main + word (24 * n) + 8) 8)
        (readLE first (main + word (24 * n) + 16) 8) := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have size := (k.word count.1).trans count.2
  go_step text 77 run [r1, r6]
  rw [word_int (by omega), word_int (by omega), ite_eq_right (by simp)]
  go_step text 77 run [r1, r2, r6, read_low, size, low_half]
  refine ⟨user.read count.1.1, ?_⟩
  rw [half_int small, half_int (by omega), ite_eq_left (by simp)]
  have back : word (i + (n + 1)) - word i = word (n + 1) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have low := signed (Nat.lt_of_le_of_lt (Nat.le_add_right i _) small)
  go_step text 77 run [r1, r2, r6, size, low, back]
  rw [above (by omega), ite_eq_right (by decide)]
  have base : readLE s.mem stk 8 = main := (k.word table.1).trans table.2
  have part (off : Nat) (le : off + 8 ≤ 24) := k.load slot off 8 le
  have access (off : Nat) (le : off + 8 ≤ 24) := (user.read slot.1).field off 8 le
  go_step text 77 run [r1, r2, r6, size, low, back, base, top_slot n, ← BitVec.add_assoc]
  refine ⟨user.read table.1.1, by simpa using access 0 (by decide), access 8 (by decide), access 16
    (by decide),
    ?_⟩
  rw [above (by omega), ite_eq_right (by decide)]
  go_step text 77 run [r0, r1, r2, r6, size, low, back, base, top_slot n, ← BitVec.add_assoc]
  refine fill user k code own free 8 8 rfl (by decide) fun m1 eq1 k own c1 text => ?_
  go_step text 77 run [r0, top_slot n, ← BitVec.add_assoc]
  refine fill user k code own free 16 8 rfl (by decide) fun m2 eq2 k own c2 text => ?_
  have quiet : readLE m2 btcdAMD64Barrier 4 = 0 := (tables.now k.frame).2
  rw [← barrier] at quiet
  go_step text 77 run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 77 run [r0, r1, top_slot n, ← BitVec.add_assoc]
  refine fill user k code own free 0 8 (BitVec.add_zero _).symm (by decide)
    fun m3 eq3 k own c3 text => ?_
  go_step text 77 run [r0, r1, r2]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨r0, by simp [put, word, BitVec.ofNat_add], r2, rfl⟩, k,
    (c1.trans c2).trans c3, ?_⟩
  have whole := header_put eq1 eq2 eq3
  have one := part 0 (by decide)
  rw [show main + word (24 * n) + BitVec.ofNat 64 0 = main + word (24 * n) from
    BitVec.add_zero _] at one
  have two : readLE s.mem (main + word (24 * n) + 8) 8 =
    readLE first (main + word (24 * n) + 8) 8 := part 8 (by decide)
  have three : readLE s.mem (main + word (24 * n) + 16) 8 =
    readLE first (main + word (24 * n) + 16) 8 := part 16 (by decide)
  rw [one, two, three] at whole
  simpa only [BitVec.add_assoc] using whole

/-- After the last header the routine returns the new slice. -/
theorem done (h : Kept p H layout sp g depth I start first (saved stk link n) cost s.mem)
    (code : Linked p I start (here, btcdAMD64GetStack)) (user : Canonical p)
    (run : Runs (here + 77) sp g s) (r0 : s.regs 0 = dst) (r1 : s.regs 1 = word n)
    (r6 : s.regs 6 = word n) (canonical : link.toNat < 2 ^ 47) :
    CheckedArrives p s fun u => Runs link (sp + 48) g u ∧
      (u.regs 0 = dst ∧ u.regs 3 = word n ∧ u.regs 1 = word n) ∧ u.mem = s.mem := by
  have ex := code.1
  have k := h
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have back : readLE s.mem (sp + 40#64) 8 = link := k.holds (40, 8, link) (by field_mem)
  go_step text run [r1, r6]
  rw [ite_eq_left (by simp)]
  go_step text run [r1, r6, back]
  exact ⟨k.get user 32 8 (by decide), k.get user 40 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, r0, trivial, trivial⟩

end BtcLean.Impl.ISA.X86.PayToHash.Get
