import BtcLean.Impl.ISA.X86.FromAltBlocks
import BtcLean.Impl.ISA.X86.StackPassStage

/-!
  # OP_FROMALTSTACK in btcd on x86-64

  Checked claims:
  * If the altstack has an item, the run moves its top item to the top of the
    main stack and returns nil.
  * For an empty altstack the run returns a script error for an invalid stack
    operation.
-/

namespace BtcLean.Impl.ISA.X86.FromAlt

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Beside Owned Holds Passed ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm main other : Word}
  {depth slots slots' d : Nat} {I : Word → Prop} {start : Memory} {xs ys : List Item} {s : State}

/-- The function passes the top item of the altstack to the main stack, or it returns
an error. -/
theorem from_alt_run (enter : GoEnter p H depth 48 here btcdAMD64OpFromAltStack I start s)
    (code : Linked p I start (here, btcdAMD64OpFromAltStack)) (needs : StackNeeds p lib H d I start)
    (deep : 248 + d ≤ depth ∧ 312 ≤ depth) (at_ : s.regs 6 = vm) (read : Span p.readable vm 1)
    (owned : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 320) main slots s.mem)
    (holds : Holds s.mem (vm + 320) main slots xs)
    (owned' : Owned p H ⟨s.regs 4, depth, 48⟩ I (vm + 288) other slots' s.mem)
    (holds' : Holds s.mem (vm + 288) other slots' ys)
    (one : Beside (vm + 320) main slots (vm + 288) other slots')
    (two : Beside (vm + 288) other slots' (vm + 320) main slots)
    (free : xs ≠ [] → ys.length < slots') (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Passed H (s.regs 4) (vm + 320) main slots (vm + 288) other slots' 40 (H.charge 24) s.mem
        (t.regs 0) t.mem xs ys) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 96)
    (rs := ranges (vm + 320) main slots ++ ranges (vm + 288) other slots') enter
    (show 96 + (depth - 96) ≤ depth by omega) (by decide)
  have mine {q o' : Word} {n : Nat} (o : Owned p H ⟨s.regs 4, depth, 48⟩ I q o' n s.mem) :=
    o.callee (k := 96) (d := depth - 96) (top := 144) enter.frame (by dsimp only; omega)
      (by simp)
  refine .block (asks b code needs.slices.user (by omega) run at_ read)
    fun u ⟨m, k, at_, r0, r3⟩ => ?_
  have first : StackStage p H layout (ranges (vm + 320) main slots) _ _ _ I start s.mem
      (vm + 320) main slots _ 0 xs s.mem := ⟨⟨b.kept, .refl⟩, mine owned, holds, fun _ mem => mem⟩
  refine (first.turn k).nip at_ needs (by omega) (by decide) r0 (i := 0) (by rw [r3]; decide)
    (by omega) (by simp [Segwit.Avoid, Layout.top]) (by decide)
    (fun t x rest eq run popped next => ?_)
    fun t eq run fault next => ?_
  · obtain rfl := StackMoves.nip_top eq
    refine .block (pushes (next.other (mine owned') holds' one) code needs.slices.user
      needs.slices.quiet enter.canonical run popped (free nofun))
      fun v ⟨run, r0, r3, last⟩ => .done ?_
    have ⟨stage, holds, holds'⟩ := next.both last two
    have ⟨back, spent⟩ := close stage run
    exact ⟨back, spent.spent.wider (fun _ mem => mem) (Nat.zero_le _), r0, holds, holds'⟩
  obtain rfl := StackMoves.nip_empty eq
  have all : Stage p H layout (ranges (vm + 320) main slots ++ ranges (vm + 288) other slots')
      _ _ _ I start s.mem _ _ t.mem := ⟨next.stage.kept, next.stage.effect.mono fun q mem =>
    ⟨q, (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _
      (List.mem_append_left _ mem)) (List.mem_append_right _), .refl q⟩⟩
  refine .block (fails (all.forget (by simp)) code needs.slices.user
    enter.canonical run fault.ne_nil) fun v ⟨run, same, r0, _⟩ => .done ?_
  rw [← same] at all
  have ⟨back, spent⟩ := close all run
  exact ⟨back, by simpa using spent.spent, by rw [r0]; exact fault.ne_nil⟩

end BtcLean.Impl.ISA.X86.FromAlt
