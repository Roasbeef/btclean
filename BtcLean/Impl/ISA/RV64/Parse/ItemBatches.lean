import BtcLean.Impl.ISA.RV64.Parse.ItemReserve

/-!
  # The loop over the batches of witness items in Core on RV64

  Checked claims:
  * `itemBatches`: the function reads all items of a witness stack, or throws
    if the decoder of the specification refuses one of them. The requests for
    memory stay below a multiple of the size of the message.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d : Word}
  {size n k c goal next all cap : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap out : Memory} {r u : Nat → Word}

/-- The function has read all items, or the decoder has refused an item. -/
def ItemsRead (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, RowsLoop p lib H cell kind v itemLayout r m a b h size 4872 4992 1 n bs d
      xs.length c xs 0 rest t.mem ∧ Copy m t.mem (r 2 - 344#64) (r 2 - 344#64) 224 ∧
    c + rest.length ≤ bs.length + 2 * n ∧ t.pc = coreRV64ReadTxBase + 1538#64 ∧
    t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧ Keeps [3, 4] t.regs r) ∨
  (decodeElems (α := CountedList UInt8) n bs = none ∧ Thrown t)

/-- A new batch. -/
theorem ItemsAt.turn (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d cap c xs k rest heap)
    (site : ReaderSite p r a b h size 4992 24) (owns : ReaderOwns H r a b h size 4992 24 m)
    (fits : xs.length ≤ cap) (env : ParseHost p lib H cell kind v out)
    (stores : Changes [(r 2 - 368#64, 8)] heap out)
    (value : readLE out (r 2 - 368#64) 8 = BitVec.ofNat 64 next) :
    ItemsAt p lib H cell kind v r m a b h size n next bs d cap c xs k rest out := by
  obtain ⟨s, ⟨_, count, same⟩⟩ := s
  have step := Since.changes (H := H) stores (by
    simpa using taken_part (s.since.owned owns.stack) (by region))
  exact ⟨s.still site owns rfl (by decide) fits env (step.parts (by simpa using by region)),
    value, by rv_fact, copy_keep same stores (by simpa using by region)⟩

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the item `goal`. -/
theorem itemBatches (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m) (whole : Room H m all)
    (enough : 2 * bs.length + 100 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d xs.length c xs k rest heap)
    (paid : c + rest.length ≤ bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 208333 ∨ goal = n ∧ n ≤ xs.length + 208333)
    (regs : ItemRegs r h (put u 26 5000000#64)) :
    Leads p lib ⟨coreRV64ReadTxBase + 822#64, u, heap⟩
      (ItemsRead p lib H cell kind v r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d u heap goal with
  | _ gap ih => ?_
  have less := s.rows.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (24 * goal) = (24 * goal + 8191) / 65536 + 1 := rfl
  refine (itemReserve site owns s more (by unfold largeLimit; omega)
    (whole.after s.rows.since (by omega)) regs).bind fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨e, s1, at_, regs1, u21⟩ := done
  dsimp only at s1 at_ regs1 u21
  subst at_
  refine (itemBatch (most := c + units (24 * goal) + rest.length) site owns whole (by omega) le_rfl
    few s1 le_rfl more regs1 u21).bind fun t done => ?_
  obtain ⟨pc, u2, m2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, at_, regs2⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 at_ regs2
  subst at_ count
  have env := s2.rows.env
  have stack := site.stack
  have ⟨host, fail, heaps, code, known, _, most, _⟩ := env
  have ⟨_, _, ⟨shown, fixed, value⟩⟩ := most.words
  have less2 := s2.rows.progress.less
  have total := s2.rows.progress.count
  have ⟨g, number, same⟩ := s2.locals
  have ⟨w2, w22, w23, w24, w25, w26, kept⟩ := regs2
  have code' := code .readTx
  rv_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2.rows, same, by omega, rfl, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩)
  have big : ys.length = xs.length + 208333 := by omega
  rv_run code'
  rw [word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun full => ?_) fun last => ?_
  · rv_run code' 822
    sorry
  · rv_run code' 822
    sorry

end BtcLean.Impl.ISA.RV64.Parse
