import BtcLean.Impl.ISA.RV64.MethodDropBlocks
import BtcLean.Impl.ISA.RV64.MethodFault

/-!
  # btcd's DropN on RV64 for the number zero

  At the end of a script Step clears the altstack with DropN and passes the
  depth of the altstack. If the altstack is empty, then DropN returns an error,
  and Step ignores it.

  Checked claims:
  * For the number zero the run returns an error. It changes no stack, and it
    allocates the error object.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Drop

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {rs : List (Word × Nat)}
  {sp g link : Word} {depth cost : Nat} {I : Word → Prop} {start first : Memory} {s : State}

/-- The method opens its frame, builds the error there and converts it. -/
theorem complains (b : Stage p H layout rs sp g depth I start first [] cost s.mem)
    (code : Linked p I start (here, btcdRV64DropN)) (run : Runs here (sp + word 56) g s)
    (back : s.regs 1 = link) (count : (s.regs 11).truncate 32 = 0#32) :
    CheckedArrives p s fun u => ∃ m ptr, Kept p H layout sp g depth I start s.mem
        [(48, 8, word 46), (40, 8, ptr), (32, 8, word 28), (0, 8, link)] 0 m ∧
      Enters btcdRV64ConvTTrampolineBase (here + 82) sp g m u ∧
      u.regs 10 = btcdRV64ScriptErrorTypeBase ∧ u.regs 11 = sp + word 32 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_open code k text run 56 56 back
  rv_step text run [count]
  rw [ite_eq_left (by decide)]
  rv_step text run []
  rv_put code k text 32 (word 28) rfl
  rv_step text run []
  rv_put code k text 40 _ rfl
  rv_step text run []
  rv_put code k text 48 (word 46) rfl
  rv_step text run []
  exact ⟨_, .refl, _, _, k, ⟨⟨by dsimp only; decide, rfl, run.thread⟩, rfl, rfl⟩,
    show here + (68#64 + (2383872 + -1020)) = btcdRV64ScriptErrorTypeBase by decide, rfl⟩

/-- The method returns the converted error. -/
theorem refuses (b : Stage p H layout rs sp g depth I start first [(0, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdRV64DropN)) (even : link &&& ~~~1 = link)
    (run : Runs (here + 82) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 10 = btcdRV64ErrorITabBase ∧ u.regs 11 = s.regs 10 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ⟨back, read⟩ := k.saved (link := link) (.head _)
  refine from_pc run.pc ?_
  rv_step text run [back, even]
  exact ⟨read, ⟨rfl, rfl, run.thread⟩, trivial⟩

/-- DropN returns an error for the number zero. -/
theorem drop_none (enter : GoEnter p H depth 24 here btcdRV64DropN I start s)
    (code : Linked p I start (here, btcdRV64DropN)) (needs : ErrorNeeds p lib H I start)
    (deep : 56 ≤ depth) (count : (s.regs 11).truncate 32 = 0#32)
    (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ StackFault p H (t.regs 10) (t.regs 11) s.mem t.mem ∧
      GoSpent H (s.regs 2) [(s.regs 2 + 8, 16)] (H.charge 24) s.mem t.mem) s := by
  obtain ⟨sp, -, at_, b, close⟩ := Stage.place (L := layout) (rs := []) (d := depth - 56) enter
    (show 56 + (depth - 56) ≤ depth by omega) (by decide)
  refine .block (complains b code at_ rfl count) fun u ⟨m, ptr, k, there, type, place⟩ => ?_
  refine (b.turn k).fault (off := 32) there needs (by decide) type place (by decide)
    (by simpa using room) fun t run fault b => ?_
  refine .block (refuses b code enter.even run) fun v ⟨run, same, r10, r11⟩ => .done ?_
  rw [← same] at b
  obtain ⟨back, spent⟩ := close b run
  refine ⟨back, ?_, by simpa using spent⟩
  rw [r10, r11, same]
  exact fault

end BtcLean.Impl.ISA.RV64.Method.Drop
