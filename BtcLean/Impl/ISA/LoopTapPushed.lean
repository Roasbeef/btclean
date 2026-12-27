import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.LoopAnswered
import BtcLean.Impl.ISA.LoopCharged

/-!
  # The state of the script loop after a signature opcode of a tapscript

  In a tapscript OP_CHECKSIG and OP_CHECKSIGADD replace their operands by one
  item and lower the budget. The first pushes a Boolean, the second a number.
  The layout is the same on both architectures.

  Checked claims:
  * The changes of such an opcode are within the bound of the loop.
  * After a success the memory holds the new state of the Script rule, for any
    new item that is readable.
  * A Boolean is such an item. The empty item may have any address.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Interpreter (encodeBool)

variable {j : Job} {v : Visit} {m heap : Memory} {C : GoAssert} {cost : Nat} {w : Int}
  {front rest : List Item} {x : Item} {J : Word → Prop} {err ptr : Word} {bit : Bool}

/-- The places outside the argument slots that the opcode changes. The new item goes above `n`
items. -/
abbrev tapChanged (pl : Place) (n : Nat) : List (Word × Nat) :=
  [(pl.vm + 296, 8), (pl.main + word (24 * n), 24), (pl.tap + 60, 4)]

/-- The change of the opcode is within the bound of the loop. -/
theorem tapChanged_spent {n : Nat} (few : n < j.pl.rows) (wide : j.pl.rows < 2 ^ 31)
    (eff : GoEffect j.p C j.H v.a.sp (tapChanged j.pl n ++ [(v.a.sp + 8, 40)]) cost m heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: tapPlaces j.pl) cost m heap := by
  refine ⟨eff.grown, fun y safe off => eff.kept y safe fun r one => ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl | rfl | rfl
  · exact off _ (.tail _ (.head _))
  · exact Nat.le_of_not_lt fun hit => Nat.not_lt.mpr
      (off (j.pl.main, 24 * j.pl.rows) (.tail _ (.tail _ (.head _))))
        (Handler.slot_part few wide y hit)
  · exact off _ (.tail _ (.tail _ (.tail _ (.head _))))
  exact off _ (.head _)

/-- After a success the memory holds the new state. The new item `x` has the place of the
operands `front`, and `w` is the new budget. -/
theorem Given.tap_pushed (given : Given j v m) (tap : j.ctx.sigVersion = .tapscript)
    (loaded : Handler.Items (Handler.ground j v m) (front ++ rest) m)
    (few : rest.length < j.pl.rows) (nil : err = 0)
    (depth : readLE heap (j.pl.vm + 296) 8 = word (rest.length + 1))
    (row : RV64.NewEngine.SliceAt heap (j.pl.main + word (24 * rest.length)) x.ptr
      (word x.bytes.length) (word x.cap))
    (fresh : ∀ y, J y → j.H.live heap y ∧ ¬j.H.live m y)
    (seen : x.At j.p (fun y => v.I y ∨ J y) heap)
    (left : readLE heap (j.pl.tap + 60) 4 = (BitVec.ofInt 32 w).zeroExtend 64)
    (range : 0 ≤ w ∧ w < 2 ^ 31)
    (eff : GoEffect j.p C j.H v.a.sp
      (tapChanged j.pl rest.length ++ [(v.a.sp + 8, 40)]) cost m heap)
    (le : cost + j.hoard w v.room ≤ j.fee + j.hoard v.st.validationWeight v.room) :
    After j v m (.ok { v.st with stack := x.bytes :: rest.map Item.bytes, validationWeight := w })
      err heap := by
  have cell (i : Nat) {r : Word × Nat} (small : i < 10)
      (eq : (cells j.pl v.conds v.room .tapscript)[i]? = some r) :
      r ∈ cells j.pl v.conds v.room j.ctx.sigVersion := by
    rw [tap]
    exact List.mem_of_getElem? eq
  have total := given.holds.owned _ (cell 1 (r := (j.pl.vm + 296, 8)) (by decide) rfl)
  have rows := given.holds.owned _ (cell 5 (r := (j.pl.main, 24 * j.pl.rows)) (by decide) rfl)
  have budget := given.holds.owned _ (cell 9 (r := (j.pl.tap + 60, 4)) (by decide) rfl)
  have top := given.area.2
  have wide : j.pl.rows < 2 ^ 31 := given.holds.engine.short
  have clear : Apart (j.pl.tap + 60, 4) (j.pl.main, 24 * j.pl.rows) := by
    have one : (cells j.pl v.conds v.room j.ctx.sigVersion)[9]? = some (j.pl.tap + 60, 4) := by
      rw [tap]
      rfl
    have two : (cells j.pl v.conds v.room j.ctx.sigVersion)[5]? =
        some (j.pl.main, 24 * j.pl.rows) := by
      rw [tap]
      rfl
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp one
    obtain ⟨lt', eq'⟩ := List.getElem?_eq_some_iff.mp two
    exact eq ▸ eq' ▸ given.holds.cell_apart lt lt' (by decide)
  -- The other items are still there.
  have kept (off n : Nat) (inner : off + n ≤ 24 * rest.length) :
      readLE heap (j.pl.main + word off) n = readLE m (j.pl.main + word off) n := by
    refine eff.read (rows.safe.field off n (by dsimp only; omega)) fun r one => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at one
    rcases one with rfl | rfl | rfl | rfl
    · exact given.stage.apart.field off n (by change _ ≤ 24 * j.pl.rows; omega)
    · exact (StackPush.previous j.pl.main few
        (by omega)).field off n inner
    · exact clear.reads.field off n (by dsimp only; omega)
    exact (rows.frame given.frame (off := 8) (l := 40) (by omega)).field off n
      (by dsimp only; omega)
  have still : ∀ y, v.I y → heap y = m y := fun y mem =>
    eff.kept y (given.frame.safe y mem) fun r one => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at one
      rcases one with rfl | rfl | rfl | rfl
      · exact total.apart y mem
      · exact Nat.le_of_not_lt fun hit => Nat.not_lt.mpr (rows.apart y mem)
          (Handler.slot_part few wide y hit)
      · exact budget.apart y mem
      exact given.frame.spare (l := 8) (by omega) y mem
  have stacked : Stacked j.p (fun y => v.I y ∨ J y) heap (j.pl.vm + 296) j.pl.main j.pl.rows
      (x :: rest) := by
    refine ⟨depth, by simp only [List.length_cons]; omega,
      ⟨row, loaded.2.2.1.below.kept kept⟩, fun y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact seen
    exact item_kept (loaded.2.2.2 y (List.mem_append_right _ old))
      fun z own => ⟨.inl own, still z own⟩
  exact given.charged tap (tapChanged_spent few wide eff) le nil fresh stacked left range

/-- A Boolean as an item. True is one new byte, and false is an empty slice at any address. -/
theorem truth_item {p : Permissions} {I : Word → Prop} {H : GoHeap}
    (value : bit = true →
      Span p.readable ptr 1 ∧ heap ptr = 1 ∧ ¬H.live m ptr ∧ H.live heap ptr) :
    ∃ (J : Word → Prop) (x : Item), (∀ y, J y → H.live heap y ∧ ¬H.live m y) ∧
      x = ⟨ptr, bit.toNat, encodeBool bit⟩ ∧ x.At p (fun y => I y ∨ J y) heap := by
  cases bit with
  | false =>
    exact ⟨fun _ => False, _, nofun, rfl, ⟨by change ptr.toNat + 0 ≤ _; omega, nofun⟩, nofun,
      Nat.zero_le _, le_rfl, (by decide : 0 < 2 ^ 63)⟩
  | true => exact bool_item (bit := true) (value rfl)

end BtcLean.Impl.ISA.Loop
