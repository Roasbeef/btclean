import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopAnswered
import BtcLean.Impl.ISA.X86.CheckNeeds
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.OpCheckSigAnswer

/-!
  # The state of the script loop after btcd's x86-64 signature opcodes

  OP_CHECKSIG and OP_CHECKMULTISIG replace their operands by one Boolean. The
  engine then holds a shorter main stack, the slot of the answer and the number
  of counted operations.

  Checked claims:
  * The changes of an opcode are within the bound of the loop.
  * After a success the memory holds the new state of the Script rule.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (encodeBool)

variable {j : Job} {v : Visit} {m heap : Memory} {ops cost : Nat} {front rest : List Item}
  {t : State} {bit : Bool}

/-- The change of the opcode is within the bound of the loop. -/
theorem changed_spent {rs : List (Word × Nat)}
    (eff : GoEffect j.p writerAssert j.H v.a.sp (rs ++ [(v.a.sp + 8, 40)]) cost m heap)
    (inside : ∀ r ∈ rs, ∃ q ∈ [(j.pl.vm + 296, 8), (j.pl.vm + 376, 8), (j.pl.main, 24 * j.pl.rows)],
      Inside r q) :
    GoSpent j.H v.a.sp (slots v.a.sp ::
      [(j.pl.vm + 296, 8), (j.pl.vm + 376, 8), (j.pl.main, 24 * j.pl.rows)]) cost m heap := by
  refine ⟨eff.grown, fun x safe off => eff.kept x safe fun r one => ?_⟩
  rcases List.mem_append.mp one with one | one
  · obtain ⟨q, mem, part⟩ := inside r one
    exact part.outside (off q (.tail _ mem))
  obtain rfl := List.mem_singleton.mp one
  exact off _ (.head _)

/-- The places outside the argument slots that an opcode changes if it answers.
The answer goes above `n` items. -/
def changed (pl : Place) (n : Nat) : List (Word × Nat) :=
  [(pl.vm + 296, 8), (pl.vm + 376, 8), (StackPush.slot pl.main n, 24)]

/-- After a success the memory holds the new state. The answer has the place of
the items `front`, and the script has counted `ops` operations. -/
theorem pushed_after (given : Given j v m)
    (loaded : Handler.Items (Handler.ground j v m) (front ++ rest) m)
    (few : rest.length < j.pl.rows) (nil : t.regs 0 = 0)
    (depth : readLE t.mem (j.pl.vm + 296) 8 = word (rest.length + 1))
    (count : readLE t.mem (j.pl.vm + 376) 8 = word ops) (limit : ops ≤ 201)
    (pushed : OpCheckSig.Pushed j.p j.H bit (StackPush.slot j.pl.main rest.length) m t.mem)
    (eff : GoEffect j.p writerAssert j.H v.a.sp
      (changed j.pl rest.length ++ [(v.a.sp + 8, 40)]) cost m t.mem) (le : cost ≤ j.fee) :
    After j v m (.ok { v.st with stack := encodeBool bit :: rest.map Item.bytes, opCount := ops })
      (t.regs 0) t.mem := by
  have own (i : Nat) {r : Word × Nat}
      (eq : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some r) :=
    given.holds.owned r (List.mem_of_getElem? eq)
  have total := own 1 (r := (j.pl.vm + 296, 8)) rfl
  have used := own 4 (r := (j.pl.vm + 376, 8)) rfl
  have rows := own 5 (r := (j.pl.main, 24 * j.pl.rows)) rfl
  have top := given.area.2
  have wide : j.pl.rows < 2 ^ 31 := given.holds.engine.short
  have base (b : Word) : b + word 0 = b := BitVec.add_zero _
  -- The new item is one new byte, or it is empty.
  obtain ⟨ptr, row, value⟩ : ∃ ptr, RV64.NewEngine.SliceAt t.mem
      (StackPush.slot j.pl.main rest.length) ptr (word bit.toNat) (word bit.toNat) ∧
      if bit then
        Span j.p.readable ptr 1 ∧ t.mem ptr = 1 ∧ ¬j.H.live m ptr ∧ j.H.live t.mem ptr
      else ptr = 0 := by
    cases bit with
    | false => exact ⟨0, pushed, rfl⟩
    | true =>
      obtain ⟨ptr, row, new, stored⟩ := pushed
      have one := stored 0 (by decide)
      have free := new.free 0 (by decide)
      have live := new.live 0 (by decide)
      rw [base] at one free live
      exact ⟨ptr, row, new.read, one, free, live⟩
  obtain ⟨J, x, fresh, eq, seen⟩ := bool_item (I := v.I) value
  have size : (encodeBool bit).length = bit.toNat := by cases bit <;> rfl
  -- The other items are still there.
  have kept (off n : Nat) (inner : off + n ≤ 24 * rest.length) :
      readLE t.mem (j.pl.main + word off) n = readLE m (j.pl.main + word off) n := by
    refine eff.read (rows.safe.field off n (by dsimp only; omega)) fun r one => ?_
    simp only [changed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at one
    rcases one with rfl | rfl | rfl | rfl
    · exact given.stage.apart.field off n (by change _ ≤ 24 * j.pl.rows; omega)
    · have clear : DisjointRead (j.pl.vm + 376) 8 j.pl.main (24 * j.pl.rows) :=
        (given.holds.cell_apart (i := 4) (k := 5) (by simp [cells, openWords])
          (by simp [cells, openWords]) (by decide)).reads
      exact clear.field off n (by omega)
    · exact (StackPush.previous j.pl.main few
        (by omega)).field off n inner
    exact (rows.frame given.frame (off := 8) (l := 40) (by omega)).field off n
      (by dsimp only; omega)
  have still : ∀ y, v.I y → t.mem y = m y := fun y mem =>
    eff.kept y (given.frame.safe y mem) fun r one => by
      simp only [changed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at one
      rcases one with rfl | rfl | rfl | rfl
      · exact total.apart y mem
      · exact used.apart y mem
      · exact Nat.le_of_not_lt fun hit => Nat.not_lt.mpr (rows.apart y mem)
          (Handler.slot_part few wide y hit)
      exact given.frame.spare (l := 8) (by omega) y mem
  have stacked : Stacked j.p (fun y => v.I y ∨ J y) t.mem (j.pl.vm + 296) j.pl.main j.pl.rows
      (x :: rest) := by
    refine ⟨depth, by simp only [List.length_cons]; omega,
      ⟨?_, loaded.2.2.1.below.kept kept⟩, fun y mem => ?_⟩
    · subst eq
      change RV64.NewEngine.SliceAt _ _ _ (word (encodeBool bit).length) _
      rw [size]
      exact row
    rcases List.mem_cons.mp mem with rfl | old
    · exact seen
    exact item_kept (loaded.2.2.2 y (List.mem_append_right _ old))
      fun z own => ⟨.inl own, still z own⟩
  have after := given.counted (changed_spent eff fun r one => by
    simp only [changed, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl | rfl
    · exact ⟨_, .head _, .refl _⟩
    · exact ⟨_, .tail _ (.head _), .refl _⟩
    exact ⟨_, .tail _ (.tail _ (.head _)), 24 * rest.length, rfl, by dsimp only; omega⟩) le nil
    (fun y new => fresh y new) stacked count limit
  subst eq
  exact after

end BtcLean.Impl.ISA.X86
