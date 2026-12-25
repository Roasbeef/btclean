import BtcLean.Impl.ISA.X86.ExecuteSwitchScratch
import BtcLean.Impl.ISA.X86.PayToHashSet
import BtcLean.Impl.ISA.X86.PayToHashTail

/-!
  # The choice of the next script in Step on x86-64

  Checked claims:
  * If the index names a script of the list, Step loads its slice.
  * If it is the length of the list, Step reports that it is done.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g vm main bp ra data len room : Word}
  {depth cost i n : Nat} {I : Word → Prop} {start first : Memory} {s : State} {v : View}

/-- After SetStack, Step goes on with the engine. -/
theorem resume (b : Stage p H layout (engineWrites vm main) sp g depth I start first
      (links sp vm bp ra) cost s.mem)
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (here + 997) sp g s) :
    CheckedArrives p s fun u => Runs (here + 1220) sp g u ∧ u.regs 2 = vm ∧ u.mem = s.mem := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1220 run [known% k 256 8 (vm)]
  refine ⟨k.get user 256 8 (by decide), ?_⟩
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, rfl, rfl⟩

/-- Step loads the slice of the script that the index names. -/
theorem select (b : Stage p H layout (engineWrites vm main) sp g depth I start first
      (links sp vm bp ra) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (here + 1220) sp g s) (r2 : s.regs 2 = vm)
    (index : v.index = word i) (count : v.count = word n) (more : i < n) (small : n < 2 ^ 31)
    (slot : Source p H ⟨sp, depth, layout.top⟩ s.mem (v.list + word (24 * i)) 24)
    (header : SliceAt s.mem (v.list + word (24 * i)) data len room)
    (apart : DisjointRead vm 440 (v.list + word (24 * i)) 24) (some' : len ≠ 0) :
    CheckedArrives p s fun u => Runs (here + 1478) sp g u ∧
      (u.regs 2 = 0 ∧ u.regs 0 = 0 ∧ u.regs 1 = 0 ∧ u.regs 8 = data ∧ u.regs 9 = len ∧
        u.regs 6 = room) ∧
      Stage p H layout (engineWrites vm main) sp g depth I start first (links sp vm bp ra)
        cost u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with separator := 0 } : View).fields main) := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1478 run [r2, (field% e 152 8 (v.index)).trans index,
    (field% e 136 8 (v.count)).trans count]
  refine ⟨e.get user 152 8 (by decide), e.get user 136 8 (by decide), ?_⟩
  rw [Get.word_int (by omega), Get.word_int (by omega), ite_eq_right (by simpa using more)]
  go_step text 1478 run []
  have low (h : (decide ((word n).toNat < (word i).toNat) || word n == word i) = true) : False := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, word, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat] at h
    omega
  rw [ite_eq_right low]
  have at0 : v.list + (word i + word i <<< 1) <<< 3 = v.list + word (24 * i) :=
    congrArg _ (Set.slot_index i)
  have at1 : v.list + ((word i + word i <<< 1) <<< 3 + 8) = v.list + word (24 * i) + 8 := by
    rw [← BitVec.add_assoc, at0]
  have at2 : v.list + ((word i + word i <<< 1) <<< 3 + 16) = v.list + word (24 * i) + 16 := by
    rw [← BitVec.add_assoc, at0]
  have part (off : Nat) (le : off + 8 ≤ 24) := (user.read slot.1).field off 8 le
  have one : UserSpan p.readable (v.list + word (24 * i) + 8) 8 := part 8 (by decide)
  have two : UserSpan p.readable (v.list + word (24 * i) + 16) 8 := part 16 (by decide)
  have zero : UserSpan p.readable (v.list + word (24 * i)) 8 := by simpa using part 0 (by decide)
  go_step text 1478 run [r2, field% e 128 8 (v.list), at1, header.2.1]
  refine ⟨e.get user 128 8 (by decide), one, ?_⟩
  rw [ite_eq_left (by simpa using some')]
  go_step text 1478 run [r2]
  refine e.write user b code 168 8 (({ v with separator := 0 } : View).fields main) rfl rfl
    (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  have spared (off : Nat) (le : off + 8 ≤ 24) := eq ▸
    ((apart.storeField 168 8 (by decide)).field off 8 le).read_store s.mem 0
  have header : SliceAt m (v.list + word (24 * i)) data len room :=
    ⟨by simpa using (spared 0 (by decide)).trans (by simpa using header.1),
      (spared 8 (by decide)).trans header.2.1, (spared 16 (by decide)).trans header.2.2⟩
  go_step text 1478 run [r2, (field% e 152 8 (v.index)).trans index,
    (field% e 136 8 (v.count)).trans count]
  refine ⟨e.get user 152 8 (by decide), e.get user 136 8 (by decide), ?_⟩
  rw [Get.word_int (by omega), Get.word_int (by omega), ite_eq_right (by simpa using more)]
  go_step text 1478 run []
  rw [ite_eq_right (by
    simp only [word, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    omega)]
  go_step text 1478 run [r2, field% e 128 8 (v.list), field% e 80 2 (0), at0, at1, at2, header.1,
    header.2.1, header.2.2]
  refine ⟨e.get user 128 8 (by decide), e.get user 80 2 (by decide), zero, one, two, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text 1478 run []
  have ptr : readLE m (v.list + word (24 * i)) 8 = data := by simpa using header.1
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, ⟨rfl, rfl, rfl, ptr, rfl, rfl⟩, b, e⟩

/-- The index is the length of the list, so Step is done. -/
theorem last (b : Stage p H layout (engineWrites vm main) sp g depth I start first
      (links sp vm bp ra) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (code : Linked p I start (here, btcdAMD64EngineStep)) (user : Canonical p)
    (run : Runs (here + 1220) sp g s) (r2 : s.regs 2 = vm)
    (index : v.index = word n) (count : v.count = word n) (small : n < 2 ^ 31) :
    CheckedArrives p s fun u => Runs (here + 1667) sp g u ∧
      Stage p H layout (engineWrites vm main) sp g depth I start first (links sp vm bp ra)
        cost u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with separator := 0 } : View).fields main) := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 1667 run [r2, (field% e 152 8 (v.index)).trans index,
    (field% e 136 8 (v.count)).trans count]
  refine ⟨e.get user 152 8 (by decide), e.get user 136 8 (by decide), ?_⟩
  rw [Get.word_int (by omega), ite_eq_left (by simp)]
  go_step text 1667 run [r2]
  refine e.write user b code 168 8 (({ v with separator := 0 } : View).fields main) rfl rfl
    (by decide) (fun q => read_word _ _ q) fun m eq b e text => ?_
  go_step text 1667 run [r2, (field% e 152 8 (v.index)).trans index,
    (field% e 136 8 (v.count)).trans count]
  refine ⟨e.get user 152 8 (by decide), e.get user 136 8 (by decide), ?_⟩
  rw [Get.word_int (by omega), ite_eq_left (by simp)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, run.stack, run.thread, run.low,
    run.high⟩, b, e⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
