import BtcLean.Impl.ISA.RV64.FromAltBlocks
import BtcLean.Impl.ISA.RV64.MethodPass

/-!
  # OP_FROMALTSTACK in btcd on RV64

  Checked claims:
  * If the altstack has an item, the run moves its top item to the top of the
    main stack and returns nil.
  * For an empty altstack the run returns a script error for an invalid stack
    operation.
-/

namespace BtcLean.Impl.ISA.RV64.Method.FromAlt

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Beside Owned Holds Passed ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {vm main other : Word}
  {depth slots slots' : Nat} {I : Word → Prop} {start : Memory} {xs ys : List Item} {s : State}

/-- The function passes the top item of the altstack to the main stack, or it returns
an error. -/
theorem from_alt_run (enter : GoEnter p H depth 48 here btcdRV64OpFromAltStack I start s)
    (code : Linked p I start (here, btcdRV64OpFromAltStack)) (needs : StackNeeds p lib H I start)
    (deep : 296 ≤ depth) (at_ : s.regs 14 = vm) (read : Span p.readable vm 1)
    (owned : Owned p H ⟨s.regs 2, depth, 48⟩ I (vm + 320) main slots s.mem)
    (holds : Holds s.mem (vm + 320) main slots xs)
    (owned' : Owned p H ⟨s.regs 2, depth, 48⟩ I (vm + 288) other slots' s.mem)
    (holds' : Holds s.mem (vm + 288) other slots' ys)
    (one : Beside (vm + 320) main slots (vm + 288) other slots')
    (two : Beside (vm + 288) other slots' (vm + 320) main slots)
    (free : xs ≠ [] → ys.length < slots') (room : H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Passed H (s.regs 2) (vm + 320) main slots (vm + 288) other slots' 40 (H.charge 24) s.mem
        (t.regs 10) t.mem xs ys) s := by
  obtain ⟨sp, rfl, run, b, close⟩ := Stage.place (L := layout) (d := depth - 104)
    (rs := ranges (vm + 320) main slots ++ ranges (vm + 288) other slots') enter
    (show 104 + (depth - 104) ≤ depth by omega) (by decide)
  have mine {q o' : Word} {n : Nat} (o : Owned p H ⟨s.regs 2, depth, 48⟩ I q o' n s.mem) :=
    o.callee (k := 104) (d := depth - 104) (top := 152) enter.frame (by dsimp only; omega)
      (by simp)
  refine .block (asks b code run rfl at_ read) fun u ⟨m, k, at_, r10, r11⟩ => ?_
  have first : StackStage p H layout (ranges (vm + 320) main slots) _ _ _ I start s.mem
      (vm + 320) main slots _ 0 xs s.mem := ⟨⟨b.kept, .refl⟩, mine owned, holds, fun _ mem => mem⟩
  refine (first.turn k).nip at_ needs (by omega) (by decide) r10 (i := 0) (by rw [r11]; decide)
    (by omega) (by simp [Segwit.Avoid, Layout.top]) (by decide)
    (fun t x rest eq run popped next => ?_)
    fun t eq run fault next => ?_
  · obtain rfl := StackMoves.nip_top eq
    refine .block (pushes (next.other (mine owned') holds' one) code needs.slices.quiet enter.even
      run popped (free nofun)) fun v ⟨run, r10, r11, last⟩ => .done ?_
    have ⟨stage, holds, holds'⟩ := next.both last two
    have ⟨back, spent⟩ := close stage run
    exact ⟨back, spent.wider (fun _ mem => mem) (Nat.zero_le _), r10, holds, holds'⟩
  obtain rfl := StackMoves.nip_empty eq
  have all : Stage p H layout (ranges (vm + 320) main slots ++ ranges (vm + 288) other slots')
      _ _ _ I start s.mem _ _ t.mem := ⟨next.stage.kept, next.stage.effect.mono fun q mem =>
    ⟨q, (List.mem_append.mp mem).elim (fun mem => List.mem_append_left _
      (List.mem_append_left _ mem)) (List.mem_append_right _), .refl q⟩⟩
  refine .block (fails (all.forget (by simp)) code enter.even run fault.ne_nil)
    fun v ⟨run, same, r10, _⟩ => .done ?_
  rw [← same] at all
  have ⟨back, spent⟩ := close all run
  exact ⟨back, by simpa using spent, by rw [r10]; exact fault.ne_nil⟩

end BtcLean.Impl.ISA.RV64.Method.FromAlt
