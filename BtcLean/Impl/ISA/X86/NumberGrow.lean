import BtcLean.Impl.ISA.X86.NumberGrowBlocks
import BtcLean.Impl.ISA.X86.NumberPush
import BtcLean.Impl.ISA.X86.StackGrowNeeds
import BtcLean.Impl.ISA.X86.StackRoam

/-!
  # PushInt on a stack with more than 1,000 items on x86-64

  Checked claims:
  * After PushInt the stack has more than 1,000 items. If the table has no room
    for the number, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.X86.NumberPush

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk old link : Word}
  {depth rows d e bulk cost : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {l : Segwit.Fields} {x : Item} {n : Int} {s : State}

/-- The end of PushInt on a stack with more items than the limit. -/
theorem finish_crowded (needs : GrowNeeds p lib H e I start)
    (code : Linked p I start (here, btcdAMD64PushInt)) (deep : 8 + e ≤ depth)
    (r : Roaming p H layout [] sp g depth I start first stk old rows old rows
      [(120, 8, stk), (112, 8, link)] cost xs s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 first) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + 97) sp g s) (at_ : s.regs 0 = stk) (bytes : Bytes x s.regs)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, cost + H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word (layout.frame + 8)) g t ∧ True ∧
      ∃ qs main' slots' l cost ys, cost ≤ bulk ∧ 1000 < ys.length ∧
        Roaming p H layout qs sp g depth I start first stk old rows main' slots' l cost ys t.mem)
      s := by
  have user := needs.user
  by_cases fits : xs.length < rows
  · have ⟨ptr, size, cap⟩ := bytes
    exact .block (finish r.stage code user needs.quiet canonical run at_ ptr size cap fits)
      fun t ⟨run, b⟩ => .done ⟨run, trivial, [], old, rows, _, cost, _,
        (Nat.le_add_right _ _).trans (price 0 (by omega)), by rw [List.length_cons]; omega, b,
        nofun⟩
  have full : xs.length = rows := by have := r.stage.holds.room; omega
  refine .block (grows r.stage code user (by omega) run at_ bytes full (by omega))
    fun v ⟨m, k, at_, v0, sizes, type⟩ => ?_
  refine r.stage.grow needs.grows k at_ needs.body needs.type deep (by decide) v0 sizes type large.1
    large.2 (fun k le => (price k le).trans room) (of_decide_eq_true rfl) (by decide)
    fun w cap run w3 w1 grown => ?_
  refine .block (renews grown.stage.stage code user needs.quiet run rfl w3 w1
    (header.after grown.stage.stage.effect.grown) (.head _)) fun y ⟨run, regs, l, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  exact .block (appends moved.stage code user needs.quiet canonical run (full ▸ regs) l (by omega))
    fun z ⟨run, b⟩ => .done ⟨run, trivial, _, _, _, _, _, _, price cap size.2,
      by rw [List.length_cons]; omega, b, moved.free⟩

/-- PushInt on a stack with more items than the limit. -/
theorem push_crowded (enter : GoEnter p H depth 24 here btcdAMD64PushInt I start s)
    (needs : PushCode p lib H d I start) (grows : GrowNeeds p lib H e I start)
    (deep : 120 + d ≤ depth ∧ 120 + e ≤ depth) (at_ : s.regs 0 = stk)
    (arg : s.regs 3 = BitVec.ofInt 64 n) (small : n.natAbs < 2 ^ 63)
    (owned : Owned p H ⟨s.regs 4, depth, 24⟩ I stk old rows s.mem)
    (holds : Holds s.mem stk old rows xs)
    (header : GoOwned p H ⟨s.regs 4, depth, 24⟩ I stk 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, H.charge 9 + H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ True ∧
      Overfull p H (s.regs 4) stk old rows 16 bulk s.mem t.mem) s := by
  have user := needs.user
  have code := needs.push
  refine overfull_run (L := layout) (d := depth - 112) (fun _ => True) enter
    (show 112 + (depth - 112) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => ?_
  by_cases none : n = 0
  · subst none
    refine .block (zero r.stage.stage.kept code user run at_ arg)
      fun u ⟨run, k, u0, u1, u2, u3⟩ => ?_
    exact finish_crowded (x := ⟨0, 0, []⟩) grows code (by omega) ⟨r.stage.turn k, nofun⟩ header
      enter.canonical run u0 ⟨u1, u2, u3⟩ many large
      (fun k le => by have := price k le; omega) room
  have some' : BitVec.ofInt 64 n ≠ 0 := fun zero => none (by
    have := congrArg BitVec.toInt zero
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this
    simpa using this)
  refine .block (asks r.stage.stage.kept code user (by omega) run at_ arg some')
    fun u ⟨m, k, at1, u0, u3, u1⟩ => ?_
  refine k.slice (k := .byte) (len := 0) (cap := 9) needs.slices at1 needs.make (by omega)
    (by decide) needs.type u0 u3 u1 (by decide) (by decide)
    (by have := price 0 (by omega); simp only [GoElement.width, Nat.one_mul, Nat.zero_add]; omega)
    (of_decide_eq_true rfl) (by decide) fun t run k own fresh => ?_
  simp only [GoElement.width, Nat.one_mul, Nat.zero_add] at k own fresh
  refine .block (fills k (.head _) (.tail _ (.head _)) code user own fresh.free run rfl none small)
    fun w ⟨run, k, own, stored, w0, w1, w2, w3⟩ => ?_
  exact finish_crowded (x := ⟨t.regs 0, 9, encode n⟩) grows code (by omega)
    ⟨(r.stage.turn k).forget fun q mem => .tail _ mem, nofun⟩ header enter.canonical run w0
    ⟨w1, w2, w3⟩ many large (fun k le => by have := price k le; omega) room

end BtcLean.Impl.ISA.X86.NumberPush
