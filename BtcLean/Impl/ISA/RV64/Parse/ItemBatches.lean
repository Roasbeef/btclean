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
theorem ItemsAt.turn
    (s : ItemsAt p lib H cell kind v r m a b h size n goal bs d cap c xs k rest heap)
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

/-- The code has chosen the end of the next batch, or there are no more items. -/
def ItemsTurned (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  (n ≤ xs.length ∧ t.pc = coreRV64ReadTxBase + 1538#64 ∧ t.mem = heap ∧
    t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧ Keeps [3, 4] t.regs r) ∨
  ∃ next, t.pc = coreRV64ReadTxBase + 822#64 ∧ xs.length < next ∧ next ≤ n ∧
    (next = xs.length + 208333 ∨ next = n ∧ n ≤ xs.length + 208333) ∧
    ItemsAt p lib H cell kind v r m a b h size n next bs d xs.length c xs k rest t.mem ∧
    ItemRegs r h t.regs

set_option maxRecDepth 65536 in
/-- The check of the size of the next batch. -/
theorem itemCheck (limit : n ≤ sizeLimit) (few : next ≤ n) (later : xs.length < next)
    (step : next = xs.length + 208333 ∨ next = n ∧ n ≤ xs.length + 208333)
    (stack : Owned p.readable p.writable 16 (r 2 - 4992#64, 4992))
    (s : ItemsAt p lib H cell kind v r m a b h size n next bs d xs.length c xs k rest out)
    (regs : ItemRegs r h u) :
    Leads p lib ⟨coreRV64ReadTxBase + 1142#64, u, out⟩
      (ItemsTurned p lib H cell kind v r m a b h size n bs d c xs k rest heap) := by
  have ⟨host, fail, heaps, code, known, _, most, _, _⟩ := s.rows.env
  have ⟨_, _, ⟨shown, fixed, value⟩⟩ := most.words
  have ⟨g, _, _⟩ := s.locals
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := regs
  unfold sizeLimit at limit
  have code' := code .readTx
  rv_run code' 822
  rw [toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
  exact .done (.inr ⟨next, rfl, later, few, step, s, ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩⟩)

set_option maxRecDepth 65536 in
/-- The end of a batch. -/
theorem itemTurn (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m) (limit : n ≤ sizeLimit)
    (short : bs.length ≤ streamLimit)
    (s : ItemsAt p lib H cell kind v r m a b h size n xs.length bs d xs.length c xs k rest heap)
    (regs : ItemRegs r h u) :
    Leads p lib ⟨coreRV64ReadTxBase + 1112#64, u, heap⟩
      (ItemsTurned p lib H cell kind v r m a b h size n bs d c xs k rest heap) := by
  have env := s.rows.env
  have stack := site.stack
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have less := s.rows.progress.less
  have ⟨g, number, same⟩ := s.locals
  have ⟨u2, u22, u23, u24, u25, u26, kept⟩ := regs
  have small := limit
  unfold streamLimit at short
  unfold sizeLimit at small
  have code' := code .readTx
  rv_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · exact .done (.inl ⟨all, rfl, rfl, by rv_fact, by rv_fact, by dsimp only; rv_keeps⟩)
  rv_run code'
  rw [word_add] at env ⊢
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun out => Changes [(r 2 - 368#64, 8)] heap out ∧
    readLE out (r 2 - 368#64) 8 = BitVec.ofNat 64 (208333 + xs.length) ∧
    ParseHost p lib H cell kind v out) ⟨by region, by rv_fact, env⟩
    fun m1 ⟨stores, slot, env⟩ => ?_
  have s1 := s.turn site owns le_rfl env stores slot
  refine leads_branch (fun full => ?_) fun last => ?_
  · exact itemCheck limit full (by omega) (.inl (by omega)) stack s1 ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  · have code' := env.code .readTx
    rv_run code' 1142
    refine leads_pause (known := fun out => Changes [(r 2 - 368#64, 8)] m1 out ∧
      readLE out (r 2 - 368#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
      ⟨by region, by rv_fact, env⟩ fun m2 ⟨stores, slot, env⟩ => ?_
    have s2 := s1.turn site owns le_rfl env stores slot
    exact itemCheck limit le_rfl (by omega) (.inr ⟨rfl, by omega⟩) stack s2 ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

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
  have less2 := s2.rows.progress.less
  have total := s2.rows.progress.count
  refine (itemTurn site owns limit short s2 regs2).bind fun t done => ?_
  obtain ⟨pc, u3, m3⟩ := t
  rcases done with ⟨all, at_, eq, u2, u22, kept⟩ | ⟨next, at_, later, few', step', s3, regs3⟩
  · dsimp only at at_ eq u2 u22 kept
    subst at_ eq
    obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2.rows, s2.locals.same, by omega, rfl, u2, u22, kept⟩)
  · dsimp only at at_ s3 regs3
    subst at_
    have big : ys.length = xs.length + 208333 := by omega
    refine ih (n - ys.length) (by omega) s3 (by omega) later few' step' ?_ (by omega)
    have ⟨w2, w22, w23, w24, w25, w26, kept⟩ := regs3
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

end BtcLean.Impl.ISA.RV64.Parse
