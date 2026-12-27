import BtcLean.Impl.ISA.RV64.GoSliceCall
import BtcLean.Impl.ISA.RV64.MethodGrowNeeds
import BtcLean.Impl.ISA.RV64.MethodRoam
import BtcLean.Impl.ISA.RV64.NumberGrowBlocks
import BtcLean.Impl.ISA.RV64.PushNumber

/-!
  # PushInt on a stack with more than 1,000 items on RV64

  Checked claims:
  * After PushInt the stack has more than 1,000 items. If the table has no room
    for the number, it moves to a longer one.
-/

namespace BtcLean.Impl.ISA.RV64.Method.NumberPush

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Handler (Ground)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (encode)

set_option maxRecDepth 32768

variable {G : Ground} {p : Permissions} {lib : Library} {H : GoHeap} {sp g stk old link : Word}
  {depth rows d bulk cost : Nat} {I : Word → Prop} {start first : Memory} {xs : List Item}
  {x : Item} {n : Int} {s : State}

/-- The end of PushInt on a stack with more items than the limit. -/
theorem finish_crowded (needs : GrowNeeds p lib H d I start)
    (code : Linked p I start (here, btcdRV64PushInt)) (deep : d ≤ depth)
    (r : Roaming p H layout [] sp g depth I start first stk old rows old rows
      [(128, 8, stk), (0, 8, link)] cost xs s.mem)
    (header : GoOwned p H ⟨sp, depth, layout.top⟩ I stk 24 first) (even : link &&& ~~~1 = link)
    (run : Runs (here + 90) sp g s) (at_ : s.regs 10 = stk) (bytes : Bytes x s.regs)
    (many : 1000 < xs.length) (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, cost + H.charge (24 * k) ≤ bulk) (room : bulk ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word layout.frame) g t ∧ True ∧
      ∃ qs main' slots' l cost ys, cost ≤ bulk ∧ 1000 < ys.length ∧
        Roaming p H layout qs sp g depth I start first stk old rows main' slots' l cost ys t.mem)
      s := by
  by_cases fits : xs.length < rows
  · exact .block (ends r.stage code needs.quiet even run at_ bytes fits)
      fun t ⟨run, b⟩ => .done ⟨run, trivial, [], old, rows, _, cost, _,
        (Nat.le_add_right _ _).trans (price 0 (by omega)), by rw [List.length_cons]; omega, b,
        nofun⟩
  have full : xs.length = rows := by have := r.stage.holds.room; omega
  refine .block (grows r.stage code run at_ bytes full (by omega))
    fun v ⟨m, k, at_, v10, sizes, type⟩ => ?_
  refine r.stage.grow needs.grows k at_ needs.jump needs.body needs.type deep (by decide) v10 sizes
    type large.1 large.2 (fun k le => (price k le).trans room) (of_decide_eq_true rfl) (by decide)
    fun w cap run w11 w12 grown => ?_
  have lined := grown.stage.owned.lined.1
  refine .block (renews grown.stage.stage code needs.quiet run rfl w11 w12
    (header.after grown.stage.stage.effect.grown) lined (.head _))
    fun y ⟨run, regs, l, c, e, words⟩ => ?_
  have moved := grown.roams (qs := []) nofun header large.2 c e words
  have size := grown.size
  exact .block (appends moved.stage code needs.quiet even run (full ▸ regs) l (by omega))
    fun z ⟨run, b⟩ => .done ⟨run, trivial, _, _, _, _, _, _, price cap size.2,
      by rw [List.length_cons]; omega, b, moved.free⟩

/-- PushInt on a stack with more items than the limit. -/
theorem push_crowded (enter : GoEnter G.p G.H depth 24 here btcdRV64PushInt G.I G.start s)
    (needs : PushCode G lib) (grows : GrowNeeds G.p lib G.H d G.I G.start)
    (deep : 120 + d ≤ depth) (at_ : s.regs 10 = stk) (arg : s.regs 11 = BitVec.ofInt 64 n)
    (small : n.natAbs < 2 ^ 63)
    (owned : Owned G.p G.H ⟨s.regs 2, depth, 24⟩ G.I stk old rows s.mem)
    (holds : Holds s.mem stk old rows xs)
    (header : GoOwned G.p G.H ⟨s.regs 2, depth, 24⟩ G.I stk 24 s.mem) (many : 1000 < xs.length)
    (large : 1003 ≤ rows ∧ rows < 2 ^ 30)
    (price : ∀ k ≤ 2 * rows, G.H.charge 9 + G.H.charge (24 * k) ≤ bulk)
    (room : bulk ≤ G.H.room s.mem) :
    Served G.p lib (fun t => Back s t ∧ True ∧
      Overfull G.H (s.regs 2) stk old rows 16 bulk s.mem t.mem) s := by
  have code := needs.text
  refine overfull_run (L := layout) (d := depth - 120) (fun _ => True) enter
    (show 120 + (depth - 120) ≤ depth by omega) (by decide) owned holds header
    fun sp run header r => ?_
  by_cases none : n = 0
  · subst none
    refine .block (zero r.stage.stage.kept code run rfl at_ arg) fun u ⟨run, k, u10, bytes⟩ => ?_
    exact finish_crowded grows code (by omega) ⟨r.stage.turn k, nofun⟩ header enter.even run u10
      bytes many large (fun k le => by have := price k le; omega) room
  have some' : BitVec.ofInt 64 n ≠ 0 := fun zero => none (by
    have := congrArg BitVec.toInt zero
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)] at this
    simpa using this)
  refine .block (asks r.stage.stage.kept code run rfl at_ arg some')
    fun u ⟨m, k, at1, u10, u11, u12⟩ => ?_
  have frame := k.frame
  have grown := k.effect.grown
  have mem := at1.mem
  have enough : G.H.charge 9 ≤ G.H.room u.mem := by
    have := price 0 (by omega)
    have := grown.room
    rw [mem]
    omega
  refine needs.alloc.enter (cap := 9) (by rw [mem]; exact needs.jump.now frame) needs.jump.1
    (by rw [mem]; exact needs.make.now frame) (by rw [mem]; exact needs.type.now frame)
    needs.type.1 at1.run.pc at1.link (by decide) u10 u11 u12 (by decide) enough fun t reply => ?_
  have call := k.called (n := 0) at1 ⟨reply.grown, fun x safe _ => reply.kept x safe⟩
    (of_decide_eq_true rfl) (by decide)
  have fresh := reply.fresh
  rw [mem] at fresh
  have own := GoOwned.fresh frame reply.read reply.write fresh reply.live
  refine .block (fills call code own (fun i lt live => fresh i lt (grown.live _ live))
    ⟨reply.pc.trans at1.link, reply.stack.trans at1.run.stack, reply.thread.trans at1.run.thread⟩
    rfl none small) fun w ⟨run, k, w10, bytes⟩ => ?_
  exact finish_crowded grows code (by omega)
    ⟨(r.stage.turn k).forget fun q mem => .tail _ (.tail _ mem), nofun⟩ header enter.even run w10
    bytes many large (fun k le => by have := price k le; omega) room

end BtcLean.Impl.ISA.RV64.Method.NumberPush
