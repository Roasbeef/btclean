import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.PayToHashDrop
import BtcLean.Impl.ISA.X86.PayToHashGet
import BtcLean.Impl.ISA.X86.PayToHashView

/-!
  # The end of a script in Step on x86-64

  Checked claims:
  * After the last opcode of a script, Step asks DropN to empty the alternate
    stack.
  * It then clears the counters. After the first script it asks for a copy of
    the stack. After the second it asks for the check of the top item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of Step. -/
abbrev here : Word := btcdAMD64EngineStepBase

/-- The frames of Step, the loop and Execute, with the words of the caller that
the area of the loop covers. -/
abbrev layout : Layout := ⟨304, 88⟩

/-- The words that Step, the loop and Execute saved. -/
abbrev links (sp vm bp ra : Word) : Fields :=
  [(232, 8, vm + 176), (240, 8, sp + word 272), (248, 8, btcdAMD64ExecuteLoopBase + 31),
    (256, 8, vm), (272, 8, sp + word 296), (280, 8, btcdAMD64ExecuteBase + 48), (288, 8, vm),
    (296, 8, bp), (304, 8, ra)]

/-- The frame `L` with the known words `l` has room for Step. The word of its
argument is the engine, and no known word lies in the part for its calls. -/
structure Held (L : Layout) (vm : Word) (l : Fields) : Prop where
  /-- The frame. -/
  frame : 232 ≤ L.frame
  /-- The argument. -/
  self : (256, 8, vm) ∈ l
  /-- The known words. -/
  avoid : Avoid l [(0, 232)] L.top

variable {p : Permissions} {H : GoHeap} {L : Layout} {l : Fields} {sp g vm main bp ra : Word}
  {depth cost n off k : Nat} {rs : List (Word × Nat)}
  {I : Word → Prop} {start first m : Memory} {s : State} {v : View}

/-- The frames of Step, the loop and Execute are such a frame. -/
theorem held_links : Held layout vm (links sp vm bp ra) :=
  ⟨by decide, by simp, of_decide_eq_true rfl⟩

/-- The argument lies in the slots of the frame. -/
theorem Held.top (F : Held L vm l) : 256 + 8 ≤ L.top := (F.avoid _ F.self).1

/-- The argument of Step. -/
theorem Held.engine (F : Held L vm l) (k : Kept p H L sp g depth I start first l cost m) :
    readLE m (sp + 256) 8 = vm := k.holds _ F.self

/-- The known words lie apart from each area for a call. -/
theorem Held.away (F : Held L vm l) (fits : off + k ≤ 232) : Avoid l [(off, k)] L.top := by
  intro q mem
  obtain ⟨top, apart⟩ := F.avoid q mem
  refine ⟨top, fun r one => ?_⟩
  obtain rfl := List.mem_singleton.mp one
  have := apart _ (.head _)
  have := F.top
  dsimp only at *
  omega

/-- A field of the part for the calls lies in the frame. -/
theorem Held.fits (F : Held L vm l) (fits : off + k ≤ 232) : L.Fits off k :=
  .inl (fits.trans F.frame)

/-- Such an area is smaller than the frame. -/
theorem Held.under (F : Held L vm l) (fits : k ≤ 232) : k ≤ L.frame := fits.trans F.frame

/-- It lies below the end of the slots. -/
theorem Held.reach (F : Held L vm l) (fits : off + k ≤ 232) : off + k ≤ L.top := by
  have := F.top
  omega

/-- One more known word in this part leaves the area for a call free. -/
theorem Held.more {l' : Fields} {q : Nat × Nat × Word} (F : Held L vm l) (fits : off + k ≤ 232)
    (h : Avoid l' [(off, k)] L.top) (one : off + k ≤ q.1 ∨ q.1 + q.2.1 ≤ off)
    (inner : q.1 + q.2.1 ≤ 232) : Avoid (q :: l') [(off, k)] L.top := by
  have := F.top
  intro r mem
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨by omega, fun s two => ?_⟩
    obtain rfl := List.mem_singleton.mp two
    exact ⟨by dsimp only; omega, one⟩
  exact h r mem

/-- A small stack does not exceed the limit. -/
theorem within (few : n ≤ 1000) : ¬decide ((BitVec.truncate 32 (1000 : Word)).toInt <
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (word n)))).toInt) = true := by
  have same : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (word n))) =
      BitVec.truncate 32 (word n) := by simp
  rw [same, Get.half_int (by omega), decide_eq_true_eq]
  change ¬(1000 : Int) < n
  omega

/-- At the end of a script Step empties the alternate stack. -/
theorem close (F : Held L vm l) (b : Stage p H L rs sp g depth I start first
      l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 331) sp g s) (r0 : s.regs 0 = 0) (few : v.items ≤ 1000)
    (last : v.script.2.1 = word n ∧ v.offset = word n) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with ordinal := v.ordinal + 1 } : View).fields main) ∧
      Enters btcdAMD64DropNBase (here + 453) sp g m u ∧ u.regs 0 = vm + 320 ∧ u.regs 3 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  rw [ite_eq_right (by decide)]
  go_step text run [F.engine k, field% e 296 8 (word v.items), field% e 328 8 (0)]
  refine ⟨k.get user 256 8 F.top, e.get user 296 8 (by decide), e.get user 328 8 (by decide),
    ?_⟩
  rw [ite_eq_right (within few)]
  go_step text run [field% e 160 8 (v.ordinal)]
  rw [and_assoc]
  refine ⟨e.get user 160 8 (by decide), ?_⟩
  refine e.write user mine b code 160 8 (({ v with ordinal := v.ordinal + 1 } : View).fields main)
    rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run [field% e 248 8 (0)]
  refine ⟨e.get user 248 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [(field% e 184 8 (v.script.2.1)).trans last.1,
    (field% e 204 4 (v.offset)).trans last.2]
  refine ⟨e.get user 184 8 (by decide), e.get user 204 4 (by decide), ?_⟩
  rw [ite_eq_right (by simp)]
  go_step text run [field% e 360 8 (0)]
  refine ⟨e.get user 360 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [field% e 328 8 (0)]
  exact ⟨e.get user 328 8 (by decide), b.kept.below user deep, by dsimp only; decide, _, .refl, _,
    b, e, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- Step clears its counters. After the first script it asks for a copy of the
main stack. -/
theorem save (F : Held L vm l) (b : Stage p H L rs sp g depth I start first
      l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 453) sp g s) (index : v.index = 0) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with ordinal := 0, counted := 0, index := 1 } : View).fields main) ∧
      Enters btcdAMD64GetStackBase (here + 523) sp g m u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [F.engine k]
  refine ⟨k.get user 256 8 F.top, ?_⟩
  refine e.write user mine b code 376 8 (({ v with counted := 0 } : View).fields main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  refine e.write user mine b code 160 8 (({ v with counted := 0, ordinal := 0 } : View).fields
    main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run [(field% e 152 8 (v.index)).trans index]
  refine ⟨e.get user 152 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [field% e 82 1 (1)]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  refine e.write user mine b code 152 8
    (({ v with ordinal := 0, counted := 0, index := 1 } : View).fields main) rfl rfl (by decide)
    (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  exact ⟨b.kept.below user deep, by dsimp only; decide, _, .refl, _,
    b, e, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- After the second script Step asks for the check of the top item. -/
theorem judge (F : Held L vm l) (b : Stage p H L rs sp g depth I start first
      l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 453) sp g s) (index : v.index = 1) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H L rs sp g depth I start first l cost m ∧
      Engine p H ⟨sp, depth, L.top⟩ I m vm main
        (({ v with ordinal := 0, counted := 0, index := 2 } : View).fields main) ∧
      Enters btcdAMD64CheckErrorConditionBase (here + 655) sp g m u ∧ u.regs 0 = vm ∧
        u.regs 3 = 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [F.engine k]
  refine ⟨k.get user 256 8 F.top, ?_⟩
  refine e.write user mine b code 376 8 (({ v with counted := 0 } : View).fields main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  refine e.write user mine b code 160 8 (({ v with counted := 0, ordinal := 0 } : View).fields
    main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run [(field% e 152 8 (v.index)).trans index]
  refine ⟨e.get user 152 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  go_step text run [field% e 82 1 (1)]
  refine ⟨e.get user 82 1 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  refine e.write user mine b code 152 8
    (({ v with ordinal := 0, counted := 0, index := 2 } : View).fields main) rfl rfl (by decide)
    (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text run []
  exact ⟨b.kept.below user deep, by dsimp only; decide, _, .refl, _,
    b, e, ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- After the redeem script Step has no more scripts. -/
theorem finish (F : Held L vm l) (b : Stage p H L rs sp g depth I start first
      l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (here + 453) sp g s) (index : v.index = 2) (plain : v.program = 0) :
    CheckedArrives p s fun u => Runs (here + 1220) sp g u ∧ u.regs 2 = vm ∧
      Stage p H L rs sp g depth I start first l cost
        u.mem ∧
      Engine p H ⟨sp, depth, L.top⟩ I u.mem vm main
        (({ v with ordinal := 0, counted := 0, index := 3 } : View).fields main) := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1220 run [F.engine k]
  refine ⟨k.get user 256 8 F.top, ?_⟩
  refine e.write user mine b code 376 8 (({ v with counted := 0 } : View).fields main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text 1220 run []
  refine e.write user mine b code 160 8 (({ v with counted := 0, ordinal := 0 } : View).fields
    main) rfl
    rfl (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text 1220 run [(field% e 152 8 (v.index)).trans index]
  refine ⟨e.get user 152 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 1220 run []
  go_step text 1220 run []
  go_step text 1220 run [(field% e 392 8 (v.program)).trans plain]
  refine ⟨e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 1220 run []
  refine e.write user mine b code 152 8
    (({ v with ordinal := 0, counted := 0, index := 3 } : View).fields main) rfl rfl (by decide)
    (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text 1220 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, b, e⟩

/-- The place of the write barrier flag. -/
theorem barrier : here + 8697520#64 = btcdAMD64Barrier := by decide

/-- Step keeps the copy of the stack in the engine. -/
theorem keep {ptr len room : Word} (F : Held L vm l)
    (b : Stage p H L rs sp g depth I start first
      l cost s.mem)
    (e : Engine p H ⟨sp, depth, L.top⟩ I s.mem vm main (v.fields main))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (tables : Opcodes p I start) (run : Runs (here + 523) sp g s) (r0 : s.regs 0 = ptr)
    (r3 : s.regs 3 = len) (r1 : s.regs 1 = room) :
    CheckedArrives p s fun u => Runs (here + 1220) sp g u ∧ u.regs 2 = vm ∧
      Stage p H L rs sp g depth I start first l cost
        u.mem ∧
      Engine p H ⟨sp, depth, L.top⟩ I u.mem vm main
        (({ v with saved := (ptr, len, room) } : View).fields main) := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1220 run [F.engine k]
  refine ⟨k.get user 256 8 F.top, ?_⟩
  refine e.write user mine b code 272 8 (({ v with saved := (v.saved.1, len, v.saved.2.2) } :
    View).fields main) rfl rfl (by decide) (fun q => (read_word _ _ q).trans r3)
    fun m eq b e text => ?_
  go_step text 1220 run []
  refine e.write user mine b code 280 8 (({ v with saved := (v.saved.1, len, room) } :
    View).fields main) rfl rfl (by decide) (fun q => (read_word _ _ q).trans r1)
    fun m eq b e text => ?_
  have quiet : readLE m btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text 1220 run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 1220 run []
  refine e.write user mine b code 264 8 (({ v with saved := (ptr, len, room) } :
    View).fields main) rfl rfl (by decide) (fun q => (read_word _ _ q).trans r0)
    fun m eq b e text => ?_
  go_step text 1220 run []
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, b, e⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
