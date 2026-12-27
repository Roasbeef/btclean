import BtcLean.Impl.ISA.RV64.Parse.ItemLocals
import BtcLean.Impl.ISA.RV64.Parse.ItemRound
import BtcLean.Impl.ISA.RV64.Parse.RowsStill

/-!
  # A batch of witness items in Core on RV64

  Core makes room for at most 208,333 items at a time and fills it with the
  loop of this module.

  Checked claims:
  * `itemBatch`: the loop fills the batch, or throws if the decoder of the
    specification refuses an item.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n goal most all k c cap : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap out : Memory} {r u : Nat → Word}

/-- The facts at the start of each round. An item takes at least one byte. -/
structure ItemsAt (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal : Nat) (bs : List UInt8) (d : Word)
    (cap c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8)
    (heap : Memory) : Prop where
  /-- The vector. -/
  rows : RowsLoop p lib H cell kind v itemLayout r m a b h size 4872 4992 1 n bs d cap c xs k rest
    heap
  /-- The locals. -/
  locals : ItemLocals r n goal m heap

/-- The batch is complete, or the decoder has refused an item. The requests so
far and the bytes that are left are `most` together. -/
def ItemBatch (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n goal most : Nat) (bs : List UInt8)
    (d : Word) (cap : Nat) (t : State) : Prop :=
  (∃ xs k rest c, ItemsAt p lib H cell kind v r m a b h size n goal bs d cap c xs k rest t.mem ∧
    xs.length = goal ∧ c + rest.length ≤ most ∧ t.pc = coreRV64ReadTxBase + 1112#64 ∧
    ItemRegs r h t.regs) ∨ (decodeElems (α := CountedList UInt8) n bs = none ∧ Thrown t)

/-- The number of items between two addresses. -/
theorem item_count {i : Nat} (small : 24 * i < 2 ^ 63) :
    (BitVec.ofNat 64 (24 * i)).sshiftRight 3 * 12297829382473034411#64 = BitVec.ofNat 64 i :=
  count_rows (k := 3) (i := 12297829382473034411) (by decide) small

set_option maxRecDepth 65536 in
/-- The loop reads the rest of the batch. -/
theorem itemBatch (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m) (whole : Room H m all)
    (enough : most + scriptRoom ≤ all) (fits : goal ≤ cap) (few : goal ≤ n)
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d cap c xs k rest heap)
    (paid : c + rest.length ≤ most) (more : xs.length < goal) (regs : ItemRegs r h u)
    (u21 : u 21 = d + BitVec.ofNat 64 (24 * xs.length)) :
    Leads p lib ⟨coreRV64ReadTxBase + 896#64, u, heap⟩
      (ItemBatch p lib H cell kind v r m a b h size n goal most bs d cap) := by
  obtain ⟨gap, dist⟩ : ∃ gap, goal = xs.length + 1 + gap := ⟨goal - xs.length - 1, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c u heap with | _ gap ih => ?_
  obtain ⟨s, locals⟩ := s
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := s.progress.count; omega⟩
  have low : d.toNat + 24 * cap < 2 ^ 63 := s.block.low
  have spot : RowSpot H r a b h size 4992 24 (d + BitVec.ofNat 64 (24 * xs.length)) heap :=
    s.spot owns (by omega) (by decide)
  refine (itemRound s.env site spot (s.since.owned owns.stack) (s.since.owned owns.object) s.feed
    s.pair s.stop (s.more (by omega) (by decide)) (whole.after s.since (by omega)) regs u21).bind
    fun t done => ?_
  obtain ⟨pc, q, out⟩ := t
  rcases done with ⟨x, rest', one, took, at_, mid, made⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨s.progress.stuck none, thrown⟩)
  dsimp only at at_ mid made
  subst at_
  have ⟨link, stack, object, one', two, three, four, five, six, seven, eight⟩ := site
  have ⟨rowOwned, rowTaken, offStream, offBytes, offStack, offHeader, offPair⟩ := spot
  have saved := mid.step.copy (taken_part (s.since.owned owns.stack) (b := r 2 - 368#64) (k := 248)
    (by region)) (by simpa using ⟨by region, by region, by region, by region⟩)
  have s' := s.next (out := out) site owns rfl (by decide) (by omega) mid.env
    (mid.step.parts (by simpa using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (.inl .refl)),
      .inr (.inr (.inr (by region)))⟩)) (by
    rw [mid.last, BitVec.add_assoc]
    exact congrArg (d + ·) (BitVec.ofNat_add (24 * xs.length) 24).symm) mid.feed
    (made.away fun y => s.far) one took
  have ⟨limit, _, _⟩ := locals
  have locals' := locals.copied saved
  have count' : (xs ++ [x]).length = xs.length + 1 := by simp
  have first := s'.first
  have last := s'.last
  obtain ⟨g, next⟩ : ∃ g, g = (xs ++ [x]).length := ⟨_, rfl⟩
  rw [← next] at last
  change readLE out (h + 8#64) 8 = d + BitVec.ofNat 64 (24 * g) at last
  have env := mid.env
  have ⟨host, fail, heaps, code, known, rows, _, _, _⟩ := env
  have ⟨_, _, shown, fixed, inverse⟩ := rows.words
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := mid.regs
  have code' := code .readTx
  rv_run code'
  rw [add_sub_cancel_word, item_count (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun again => ?_) fun full => ?_
  · refine ih (gap - 1) (by omega) ⟨s', locals'⟩ (by omega) (by omega) ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rw [← next]; rv_fact)
      (by omega)
  · exact .done (.inl ⟨_, _, _, _, ⟨s', locals'⟩, by omega, by omega, rfl, ⟨by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩⟩)

end BtcLean.Impl.ISA.RV64.Parse
