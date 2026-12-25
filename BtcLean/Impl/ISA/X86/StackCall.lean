import BtcLean.Impl.ISA.X86.NipRun

/-!
  # Calls that work on a script stack on x86-64

  A stack method calls nipN, and an opcode calls a stack method. The caller
  keeps its frame, and the callee leaves another list of items.

  Checked claims:
  * The object seen by the callee is the one of the caller.
  * After nipN the routine goes on with the removed item and the other items, or
    with a script error and all items.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g stk main base ret : Word} {depth d top slots cost more n : Nat} {I : Word → Prop}
  {start first m heap : Memory} {l : Fields} {xs ys : List Item} {i : Int} {u : State}
  {post : State → Prop}

set_option maxRecDepth 4096

namespace StackStage

/-- The stack object as seen by the callee. -/
theorem object (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters base ret sp g m u) (deep : 8 + d ≤ depth) (fits : top ≤ 8 + L.top) :
    Owned p H ⟨u.regs 4, d, top⟩ I stk main slots u.mem ∧ Holds u.mem stk main slots xs := by
  have hidden := at_.hidden b.stage.kept.frame (by omega)
  refine ⟨?_, b.holds.after b.owned hidden.spent nofun nofun⟩
  rw [at_.1.stack]
  exact (b.owned.after hidden.grown).callee (at_.frame b.stage.kept.frame (by omega)) (k := 8) deep
    fits

/-- The callee changed the stack and its argument slots. -/
theorem visit (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) (ranges stk main slots ++ [(u.regs 4 + 8, n)]) more
      u.mem heap) (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    Stage p H L rs sp g depth I start first l (cost + more) heap ∧
      (Holds heap stk main slots ys →
        StackStage p H L rs sp g depth I start first stk main slots l (cost + more) ys heap) := by
  have ⟨total, stage⟩ := b.stage.visit at_ deep e b.mine (fun q mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact b.owned.count
    obtain rfl := List.mem_singleton.mp mem
    exact b.owned.array) avoid fits
  exact ⟨stage, fun holds => ⟨stage, b.owned.after total.grown, holds, b.mine⟩⟩

/-- The callee changed only its argument slots. -/
theorem calm (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters base ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) [(u.regs 4 + 8, n)] more u.mem heap)
    (avoid : Avoid l [(0, n)] L.top) (fits : n ≤ L.frame) :
    StackStage p H L rs sp g depth I start first stk main slots l (cost + more) xs heap := by
  have ⟨total, stage⟩ := b.stage.visit (qs := []) at_ deep e nofun nofun avoid fits
  have inside : 0 + n ≤ L.top := by unfold Layout.top; omega
  have clear {a : Word} {k : Nat} (source : Source p H ⟨sp, depth, L.top⟩ m a k) :
      Clear [(sp, n)] a k := .single (by
    simpa [word] using b.stage.kept.frame.held.apart source.2.2 inside)
  exact ⟨stage, b.owned.after total.grown, b.holds.after b.owned total.spent (clear b.owned.source)
    (clear (b.owned.used b.holds)), b.mine⟩

/-- The routine calls nipN and continues in both cases. -/
theorem nip (b : StackStage p H L rs sp g depth I start first stk main slots l cost xs m)
    (at_ : Enters btcdAMD64NipNBase ret sp g m u) (needs : StackNeeds p lib H d I start)
    (deep : 152 + d ≤ depth ∧ 216 ≤ depth) (canonical : ret.toNat < 2 ^ 47)
    (object : u.regs 0 = stk) (index : ((u.regs 3).truncate 32).toInt = i)
    (room : cost + H.charge 24 ≤ H.room first) (avoid : Avoid l [(0, 16)] L.top)
    (fits : 16 ≤ L.frame)
    (good : ∀ t x ys, StackMoves.nip i xs = some (x, ys) → Runs ret sp g t →
      Nip.Popped x t.regs →
      StackStage p H L rs sp g depth I start first stk main slots l cost ys t.mem →
      Served p lib post t)
    (bad : ∀ t, StackMoves.nip i xs = none → Runs ret sp g t →
      StackFault p H (t.regs 7) (t.regs 6) first t.mem →
      StackStage p H L rs sp g depth I start first stk main slots l (cost + H.charge 24) xs t.mem →
      Served p lib post t) :
    Served p lib post u := by
  have frame := b.stage.kept.frame
  have hidden := at_.hidden frame (by omega)
  have fits' : 24 ≤ 8 + L.top := by unfold Layout.top; omega
  have ⟨owned, holds⟩ := b.object at_ (d := depth - 8) (top := 24) (by omega) fits'
  refine (Nip.nip_run (at_.enter frame needs.nip (d := depth - 8) (by omega) fits' canonical) needs
    (by omega) object index owned holds (by
      have := b.stage.effect.grown.room
      have := hidden.grown.room
      omega)).bind fun t ⟨back, out⟩ => ?_
  rcases eq : StackMoves.nip i xs with _ | ⟨x, ys⟩ <;> rw [eq] at out
  · have ⟨fault, e⟩ := out
    exact bad t eq (at_.back back) (fault.before (b.stage.effect.grown.trans hidden.grown))
      (b.calm at_ (by omega) e avoid fits)
  have ⟨popped, holds, e⟩ := out
  exact good t x ys eq (at_.back back) popped ((b.visit at_ (by omega) e avoid fits).2 holds)

end StackStage

end BtcLean.Impl.ISA.X86
