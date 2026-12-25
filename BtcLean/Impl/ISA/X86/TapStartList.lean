import BtcLean.Impl.ISA.X86.TapStartStore
import BtcLean.Impl.ISA.X86.WitnessStartAppend

/-!
  # The longer list of scripts for a tapscript on x86-64

  Checked claims:
  * `tapLists`: the function puts the new list into the engine.
  * `tapAppends`: it stores the slice of the tapscript in the last entry of the
    list. Then it asks SetStack for the items below the tapscript.
  * `tapReads`: after SetStack the function reads the main stack back with
    GetStack, if the stack holds at most 1,000 items.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine movedWords)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (fresh_store engine_store)
open BtcLean.Impl.ISA.X86.WitnessTree (entered leafed)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data room new o : Word}
  {rs : List (Word × Nat)} {depth cost k len : Nat} {I : Word → Prop} {start first : Memory}
  {s : State} {v : Setup}

/-- The function puts the new list into the engine. -/
theorem tapLists
    (b : Stage p H layout rs sp g depth I start first
      (leafed data (word len) room k (entered link vm wit cap)) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.tapFields main o))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (tables : Opcodes p I start) (run : Runs (here + word 3590) sp g s) (r0 : s.regs 0 = new)
    (r3 : s.regs 3 = word 3) (r1 : s.regs 1 = word 4)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I new 96 s.mem) :
    CheckedArrives p s fun u => Runs (here + word 3654) sp g u ∧
      Stage p H layout rs sp g depth I start first
        (leafed data (word len) room k (entered link vm wit cap)) cost u.mem ∧
      Engine p H ⟨sp, depth, layout.top⟩ I u.mem vm main
        (({ v with list := new, limit := 4 } : Setup).tapFields main o) ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I new 96 u.mem ∧
      (u.regs 0 = vm ∧ u.regs 2 = new ∧ u.regs 3 = word 3) := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 3654 run [known% h 392 8 vm]
  refine ⟨h.get user 392 8 (by decide), ?_⟩
  have own0 := own
  have e0 := e
  refine e.write user mine b code 144 8 (({ v with limit := 4 } : Setup).tapFields main o) rfl rfl
    (by decide) (fun q => (read_word _ _ q).trans r1) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have quiet : readLE m btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text 3654 run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text 3654 run []
  have own0 := own
  have e0 := e
  refine e.write user mine b code 128 8
    (({ v with list := new, limit := 4 } : Setup).tapFields main o) rfl rfl (by decide)
    (fun q => (read_word _ _ q).trans r0) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have h := b.kept
  go_step text 3654 run [known% h 392 8 vm]
  exact ⟨h.get user 392 8 (by decide), by dsimp only; decide, _, .refl,
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩, b, e, own, rfl, r0, r3⟩

/-- The list has room at `new` for the tapscript. -/
theorem tapAppends
    (b : Stage p H layout rs sp g depth I start first
      (leafed data (word len) room k (entered link vm wit cap)) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.tapFields main o))
    (mine : ∀ r ∈ movedWords vm, r ∈ rs)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (tables : Opcodes p I start) (deep : 8 ≤ depth) (run : Runs (here + word 3654) sp g s)
    (args : s.regs 0 = vm ∧ s.regs 2 = new ∧ s.regs 3 = word 3)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I new 96 s.mem)
    (free : ∀ i, i < 96 → ¬H.live first (new + word i)) (apart : DisjointRead vm 440 new 96) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H layout rs sp g depth I start first
        (leafed data (word len) room k (entered link vm wit cap)) cost m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main
        (({ v with count := 3 } : Setup).tapFields main o) ∧
      Enters btcdAMD64SetStackBase (here + word 3775) sp g m u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = wit ∧ u.regs 1 = word (k - 2)) ∧
      RV64.NewEngine.SliceAt m (new + 48) data (word len) room ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I new 96 m := by
  obtain ⟨r0, r2, r3⟩ := args
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  have own0 := own
  have e0 := e
  refine e.write user mine b code 136 8 (({ v with count := 3 } : Setup).tapFields main o) rfl rfl
    (by decide) (fun q => (read_word _ _ q).trans r3) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have h := b.kept
  have at0 : new + ((word 3 + word 3 <<< 1) <<< 3 + -24) = new + word 48 := congrArg _ (by decide)
  have at1 : new + ((word 3 + word 3 <<< 1) <<< 3 + -16) = new + word 56 := congrArg _ (by decide)
  have at2 : new + ((word 3 + word 3 <<< 1) <<< 3 + -8) = new + word 64 := congrArg _ (by decide)
  go_step text run [known% h 144 8 (word len), r2, r3, at1]
  refine ⟨h.get user 144 8 (by decide), ?_⟩
  refine fresh_store user b e code own free apart 56 8 (by decide) fun m1 one b e own text => ?_
  have h := b.kept
  go_step text run [known% h 160 8 (room), r2, at2]
  refine ⟨h.get user 160 8 (by decide), ?_⟩
  refine fresh_store user b e code own free apart 64 8 (by decide) fun m2 two b e own text => ?_
  have h := b.kept
  have quiet : readLE m2 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 216 8 (data), r2, at0]
  refine ⟨h.get user 216 8 (by decide), ?_⟩
  go_step text run [r2, at0]
  refine fresh_store user b e code own free apart 48 8 (by decide) fun m3 three b e own text => ?_
  have h := b.kept
  go_step text run [r0, known% h 400 8 wit, known% h 192 8 (word (k - 2)), known% h 416 8 cap]
  refine ⟨h.get user 400 8 (by decide), h.get user 192 8 (by decide),
    h.get user 416 8 (by decide), ?_⟩
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, b, e,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, ⟨rfl, rfl, rfl⟩,
    PayToHash.Get.header_put (a := new + 48) (by simpa [BitVec.add_assoc] using one)
      (by simpa [BitVec.add_assoc] using two) three, own⟩

/-- The stack is set, and the function asks for its items. -/
theorem tapReads {l : Fields}
    (h : Kept p H layout sp g depth I start first ((392, 8, vm) :: l) cost s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.tapFields main o))
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word 3775) sp g s) (some' : v.data ≠ 0)
    (few : v.items ≤ 1000) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64GetStackBase (here + word 2106) sp g s.mem u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  go_step text run [known% h 392 8 vm, field% e 392 8 (v.data), field% e 384 8 1]
  refine ⟨h.get user 392 8 (by decide), e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [field% e 384 8 1]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [field% e 296 8 (word v.items)]
  refine ⟨e.get user 296 8 (by decide), ?_⟩
  have small :
      (BitVec.truncate 32 (word v.items)).toInt ≤ (BitVec.truncate 32 (1000 : Word)).toInt := by
    rw [PayToHash.Get.half_int (by omega)]
    change (v.items : Int) ≤ 1000
    omega
  rw [ite_eq_left (decide_eq_true small)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.WitnessStart
