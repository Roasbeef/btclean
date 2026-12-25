import BtcLean.Impl.ISA.X86.WitnessStartFits
import BtcLean.Impl.ISA.X86.WitnessStartList

/-!
  # The last entry of the list of scripts on x86-64

  Checked claims:
  * The function stores the slice of the new script in the last entry of the
    list. Then it asks SetStack for the items of the witness.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.PayToHash (Engine movedWords)
open BtcLean.Impl.ISA.X86.PayToHash.Tail (engine_store)

set_option maxRecDepth 32768

/-- The number of items without the script. -/
theorem word_pred {count : Nat} (some' : 1 ≤ count) : word count - 1 = word (count - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' some'
  simp only [word, Nat.add_sub_cancel]
  bv_omega

/-- The place of the last row, as the code computes it from the new length. -/
theorem last_row (new : Word) (n off : Nat) (fits : off < 24) :
    new + ((word (n + 1) + word (n + 1) <<< 1) <<< 3 + -word (24 - off)) =
      new + word (24 * n) + word off := by
  simp only [word]
  bv_omega

/-- The list has room at `new` for one more script. -/
def Appends (c : Site) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link vm main wit cap data room new : Word}
    {rs : List (Word × Nat)} {depth count len cost : Nat} {I : Word → Prop} {start first : Memory}
    {s : State} {v : Setup},
    Stage p H layout rs sp g depth I start first
      (c.slice data room len (spilled vm wit cap link count)) cost s.mem →
    Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main) →
    (∀ r ∈ movedWords vm, r ∈ rs) →
    Linked p I start (here, btcdAMD64VerifyWitnessProgram) → Canonical p →
    Opcodes p I start → 8 ≤ depth → Runs (here + word c.roomy) sp g s →
    (s.regs 0 = vm ∧ s.regs 2 = new ∧ s.regs 3 = word (v.count + 1)) →
    GoOwned p H ⟨sp, depth, layout.top⟩ I (new + word (24 * v.count)) 24 s.mem →
    ((∀ i, i < 24 → ¬H.live first (new + word (24 * v.count) + word i)) ∨
      (new + word (24 * v.count), 24) ∈ rs) →
    DisjointRead vm 440 (new + word (24 * v.count)) 24 → c.less ≤ count →
    CheckedArrives p s fun u => ∃ m,
      Stage p H layout rs sp g depth I start first (spilled vm wit cap link count) cost m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main
        (({ v with count := v.count + 1 } : Setup).fields main) ∧
      Enters btcdAMD64SetStackBase (here + word c.filled) sp g m u ∧
      (u.regs 0 = vm + 288 ∧ u.regs 3 = wit ∧ u.regs 1 = word (count - c.less)) ∧
      SliceAt m (new + word (24 * v.count)) data (word len) room ∧
      GoOwned p H ⟨sp, depth, layout.top⟩ I (new + word (24 * v.count)) 24 m

/-- Run the stores to the entry. -/
macro (name := startAppend) "start_append" size:num room:num data:num
    one:num two:num : tactic => `(tactic| (
  intro p H sp g link vm main wit cap data room new rs depth count len cost I start first s v b e
    mine code user tables deep run ⟨r0, r2, r3⟩ own free apart few
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r0]
  have own0 := own
  have e0 := e
  refine e.write user mine b code 136 8 (({ v with count := v.count + 1 } : Setup).fields main)
    rfl rfl (by decide) (fun q => (read_word _ _ q).trans r3) fun m eq b e text => ?_
  have own := engine_store e0 own0 eq (by decide)
  have k := b.kept
  have at0 : new + ((word (v.count + 1) + word (v.count + 1) <<< 1) <<< 3 + -24) =
    new + word (24 * v.count) + word 0 := last_row new v.count 0 (by decide)
  have at1 : new + ((word (v.count + 1) + word (v.count + 1) <<< 1) <<< 3 + -16) =
    new + word (24 * v.count) + word 8 := last_row new v.count 8 (by decide)
  have at2 : new + ((word (v.count + 1) + word (v.count + 1) <<< 1) <<< 3 + -8) =
    new + word (24 * v.count) + word 16 := last_row new v.count 16 (by decide)
  go_step text run [known% k $size 8 (word len), r2, r3, at1]
  refine ⟨k.get user $size 8 (by decide), ?_⟩
  refine row_store user b e code own free apart 8 8 (by decide) fun m1 one b e own text => ?_
  have k := b.kept
  go_step text run [known% k $room 8 (room), r2, at2]
  refine ⟨k.get user $room 8 (by decide), ?_⟩
  refine row_store user b e code own free apart 16 8 (by decide) fun m2 two b e own text => ?_
  have k := b.kept
  have quiet : readLE m2 btcdAMD64Barrier 4 = 0 := (tables.now b.kept.frame).2
  rw [← barrier] at quiet
  go_step text run [quiet]
  refine ⟨barrier ▸ user.read (tables.barrier.mono fun _ h => h.1), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% k $data 8 (data), r2, at0]
  refine ⟨k.get user $data 8 (by decide), ?_⟩
  go_step text run [r2, at0]
  refine row_store user b e code own free apart 0 8 (by decide) fun m3 three b e own text => ?_
  have k := b.kept
  go_step text run [r0, known% k 400 8 wit, known% k 408 8 (word count), known% k 416 8 cap]
  refine ⟨k.get user $one 8 (by decide), k.get user $two 8 (by decide),
    k.get user 416 8 (by decide), ?_⟩
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _,
    b.forget fun q mem => .tail _ (.tail _ (.tail _ mem)), e,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    ⟨rfl, rfl, by first | rfl | exact word_pred few⟩,
    PayToHash.Get.header_put (a := new + word (24 * v.count)) one two
      (three.trans (congrArg (storeLE 8 _ · _) (BitVec.add_zero _))), own⟩))

/-- The place for a key hash. -/
theorem short_appends : Appends short := by start_append 176 184 232 400 408

/-- The place for a script hash. -/
theorem long_appends : Appends long := by start_append 152 168 224 408 400

end BtcLean.Impl.ISA.X86.WitnessStart
