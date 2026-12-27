import BtcLean.Impl.ISA.RV64.GrowRowsTable
import BtcLean.Impl.ISA.RV64.MethodStage
import BtcLean.Impl.ISA.RV64.ProgramCalls

/-!
  # runtime.growslice for a long table of slices on RV64

  setStack asks growslice for a longer table when the table of the main stack is
  full. The instructions of growslice stay outside the proof, and this contract
  takes their place.

  Checked claims:
  * A routine continues after the call with a new table that starts with the old
    rows.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Method
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The library serves the append of one row to a full table of `n` rows, if there is room for
the largest new table. It spills its five arguments to the frame of the caller. -/
def GrowsRows (p : Permissions) (lib : Library) (H : GoHeap) (depth : Nat) : Prop :=
  ∀ (n : Nat) (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 48 btcdRV64GrowSliceBase btcdRV64GrowSlice I start s →
    s.regs 11 = word (n + 1) → s.regs 12 = word n → s.regs 13 = 1 → 1003 ≤ n → n < 2 ^ 30 →
    s.regs 14 = btcdRV64ByteSliceTypeBase →
    Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType s.mem →
    Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size →
    Source p H ⟨s.regs 2, depth, 48⟩ s.mem (s.regs 10) (24 * n) → (s.regs 10).toNat % 8 = 0 →
    (∀ k ≤ 2 * n, H.charge (24 * k) ≤ H.room s.mem) →
    Answers lib s fun t => Back s t ∧ t.regs 11 = word (n + 1) ∧ ∃ cap, t.regs 12 = word cap ∧
      Retabled p H (s.regs 10) (t.regs 10) n cap s.mem t.mem ∧
      GoSpent H (s.regs 2) [(s.regs 2 + 8, 40)] (H.charge (24 * cap)) s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret old : Word} {depth d cost n : Nat} {I : Word → Prop} {start first m : Memory}
  {l : Fields} {u : State} {post : State → Prop}

/-- A routine appends a row to a full table. -/
theorem grow_rows (grows : GrowsRows p lib H d)
    (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters btcdRV64GrowSliceTrampolineBase ret sp g m u)
    (jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (text : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (deep : d ≤ depth) (even : ret &&& ~~~1 = ret)
    (desc : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (at10 : u.regs 10 = old)
    (size : u.regs 11 = word (n + 1) ∧ u.regs 12 = word n ∧ u.regs 13 = 1)
    (large : 1003 ≤ n) (small : n < 2 ^ 30) (type : u.regs 14 = btcdRV64ByteSliceTypeBase)
    (source : Source p H ⟨sp, depth, L.top⟩ m old (24 * n)) (lined : old.toNat % 8 = 0)
    (room : ∀ k ≤ 2 * n, cost + H.charge (24 * k) ≤ H.room first)
    (avoid : Avoid l [(8, 40)] L.top) (fits : 48 ≤ L.frame)
    (next : ∀ t cap, Runs ret sp g t →
      Stage p H L rs sp g depth I start first l (cost + H.charge (24 * cap)) t.mem →
      t.regs 11 = word (n + 1) → t.regs 12 = word cap →
      GoOwned p H ⟨sp, depth, L.top⟩ I (t.regs 10) (24 * cap) t.mem →
      Retabled p H old (t.regs 10) n cap m t.mem →
      H.Grown (H.charge (24 * cap)) m t.mem → Served p lib post t) :
    Served p lib post u := by
  have frame := b.kept.frame
  have slots : 48 ≤ L.top := by unfold Layout.top; omega
  have hop : CheckedArrives p u fun v => Enters btcdRV64GrowSliceBase ret sp g m v ∧
      ∀ i, i ≠ 31 → v.regs i = u.regs i := by
    refine from_pc at_.run.pc ?_
    obtain ⟨v, path, pc, regs, mem⟩ := WitnessKeyHash.hopGrow jump u.mem u.regs
      (by rw [at_.mem]; exact frame.same)
    exact ⟨v, path, ⟨⟨pc, (regs 2 (by decide)).trans at_.run.stack,
      (regs 27 (by decide)).trans at_.run.thread⟩, (regs 1 (by decide)).trans at_.link,
      mem.trans at_.mem⟩, regs⟩
  refine .block hop fun v ⟨at_, regs⟩ => ?_
  have v10 := (regs 10 (by decide)).trans at10
  refine (grows n I start v (at_.enter frame text deep slots even)
    ((regs 11 (by decide)).trans size.1) ((regs 12 (by decide)).trans size.2.1)
    ((regs 13 (by decide)).trans size.2.2) large small ((regs 14 (by decide)).trans type)
    (by rw [at_.mem]; exact desc.now frame) desc.1
    (by rw [at_.run.stack, at_.mem, v10]; exact source.enter frame deep slots)
    (by rw [v10]; exact lined) (fun k le => by
      have := room k le
      have := b.effect.grown.room
      rw [at_.mem]
      omega)).run fun t ⟨back, t11, cap, t12, new, effect⟩ => ?_
  have own := new.fresh.owned (at_.mem ▸ frame)
  rw [v10, at_.mem] at new
  exact next t cap (at_.back back) (b.visit (qs := []) at_ effect nofun nofun avoid fits) t11 t12
    own new (at_.mem ▸ effect.grown)

end BtcLean.Impl.ISA.RV64
