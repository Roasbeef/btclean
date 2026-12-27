import BtcLean.Impl.ISA.RV64.MethodDropNone
import BtcLean.Impl.ISA.RV64.MethodDropRun
import BtcLean.Impl.ISA.RV64.SetStackLongPass

/-!
  # The loop of setStack for any number of items on RV64

  Checked claims:
  * The loop appends all headers of the array and returns.
  * DropN empties the stack first, for each old depth. The table stays in place.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Refill

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds Rows ranges)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link st main src : Word}
  {depth d n cap i rate fee old : Nat} {I : Word → Prop} {start first m : Memory} {s : State}
  {rs : List (Word × Nat)} {a : StackArea}

/-- The passes from the header `i` to the last one, and the return. -/
theorem long_loop (code : Linked p I start (here, btcdRV64SetStack)) (quiet : Quiet p I start)
    (grows : GrowsRows p lib H d)
    (jump : Linked p I start (btcdRV64GrowSliceTrampolineBase, btcdRV64GrowSliceTrampoline))
    (body : Linked p I start (btcdRV64GrowSliceBase, btcdRV64GrowSlice))
    (type : Constant p I start (btcdRV64ByteSliceTypeBase, btcdRV64ByteSliceType))
    (price : RowPrice H rate) (rich : fee + 3 * n * rate ≤ H.room first) (deep : d ≤ depth)
    (mine : (st, 24) ∈ rs) (used : Span (H.live first) st 24)
    (source : Source p H ⟨sp, depth, layout.top⟩ first src (24 * n)) (lined : src.toNat % 8 = 0)
    (far : Clear rs src (24 * n)) (small : n < 2 ^ 29) (even : link &&& ~~~1 = link)
    (j : Nat) : ∀ (i : Nat) (main : Word) (cap : Nat) (s : State), i + j = n →
      Pass p H sp g depth I start first rs st src link n rate fee main cap i s →
      Served p lib (fun u => Runs link (sp + word 112) g u ∧ ∃ main cap,
        cap ≤ 1003 + 2 * n ∧ n ≤ cap ∧
        Stage p H layout rs sp g depth I start first (saved st src link n)
          (fee + (cap - 1003) * rate) u.mem ∧
        Tabled p H ⟨sp, depth, layout.top⟩ I first rs st main cap u.mem ∧
        readLE u.mem (st + 8) 8 = word n ∧
        ∀ x, x < 24 * n → u.mem (main + word x) = first (src + word x)) s := by
  induction j with
  | zero =>
    intro i main cap s eq h
    obtain rfl : i = n := eq
    refine .block (done h.stage code even h.run h.held) fun u ⟨run, same⟩ =>
      .done ⟨run, main, cap, h.bound, h.count.1, ?_⟩
    rw [same]
    exact ⟨h.stage, h.tabled, h.count.2, h.copies⟩
  | succ j next =>
    intro i main cap s eq h
    refine (h.next code quiet grows jump body type price rich deep mine used source lined far
      (by omega) small).bind fun u ⟨main, cap, h⟩ => ?_
    exact next (i + 1) main cap u (by omega) h

/-- Some items have the headers in the first `k` rows. -/
theorem rows_exist (m : Memory) (main : Word) (k : Nat) :
    ∃ xs : List Item, xs.length = k ∧ Rows m main 0 xs := by
  induction k with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ k ih =>
    obtain ⟨xs, rfl, rows⟩ := ih
    have full (w : Word) : word w.toNat = w := by rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨⟨readLE m (slot main xs.length) 8, (readLE m (slot main xs.length + 16) 8).toNat,
      List.replicate (readLE m (slot main xs.length + 8) 8).toNat 0⟩ :: xs, rfl, ?_, rows⟩
    rw [Nat.zero_add]
    exact ⟨congrArg (readLE m · 8) (BitVec.add_zero _), by
      dsimp only
      rw [List.length_replicate, full], (full _).symm⟩

/-- The table with some items for a stack method. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.Tabled.object
    (t : Tabled p H a I first rs st main cap m) (few : cap < 2 ^ 31)
    (count : readLE m (st + 8) 8 = word old) (fits : old ≤ cap) :
    Owned p H a I st main cap m ∧ ∃ xs : List Item, xs.length = old ∧
      Holds m st main cap xs := by
  refine ⟨{
    fixed := ⟨by simpa [word] using Source.owned (t.header.piece 0 8 (by decide)),
      .owned (t.header.piece 16 8 (by decide))⟩
    write := t.header.write
    count := t.header.piece 8 8 (by decide)
    array := t.table
    apart := t.apart
    lined := t.lined
    small := few }, ?_⟩
  obtain ⟨xs, size, rows⟩ := rows_exist m main old
  exact ⟨xs, size, t.words.1, count.trans (by rw [size]), t.words.2, rows, by omega⟩

end BtcLean.Impl.ISA.RV64.Method.Refill
