import BtcLean.Impl.ISA.X86.Parse.ItemReserve
import BtcLean.Impl.ISA.X86.Parse.RowsStill

/-!
  # All batches of Core's witness loop on x86-64

  Checked claims:
  * `itemTurn`: the code at the end of a batch chooses the end of the next one.
  * `itemBatches`: the loop reads the rest of the items, or throws if the
    decoder refuses one of them.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since taken_part copy_keep changes_copy copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (Room itemLayout scriptRoom streamLimit sizeLimit)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d : Word}
  {size n k c goal next all cap : Nat} {bs rest : List UInt8} {xs : List (CountedList UInt8)}
  {m heap out : Memory} {r u : Nat → Word} {g : Flags}

/-- The function has read all items, or the decoder has refused an item. -/
def ItemsRead (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ d c xs rest, RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 n bs d
      xs.length c xs 0 rest t.mem ∧ Copy m t.mem (r 4 - 256#64) (r 4 - 256#64) 192 ∧
    readLE t.mem (r 4 - 304#64) 8 = r 7 ∧ c + rest.length ≤ bs.length + 2 * n ∧
    t.pc = coreAMD64ReadTxBase + 2261#64 ∧ t.fsBase = fs ∧
    t.regs 4 = r 4 - 312#64 ∧ Forward t.regs) ∨
  (decodeElems (α := CountedList UInt8) n bs = none ∧ Thrown t)

/-- A new batch. -/
theorem ItemsAt.turn
    (s : ItemsAt p lib H fs kind v l r m a b h size n goal bs d cap c xs k rest heap)
    (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m)
    (fits : xs.length ≤ cap) (env : ParseHost p lib H fs kind v out)
    (stores : Changes [(r 4 - 280#64, 8)] heap out)
    (value : readLE out (r 4 - 280#64) 8 = BitVec.ofNat 64 next) :
    ItemsAt p lib H fs kind v l r m a b h size n next bs d cap c xs k rest out := by
  obtain ⟨s, ⟨pair, item, input, _, count⟩, same⟩ := s
  have step := Since.changes (H := H) stores (by
    simpa using taken_part (s.since.owned owns.stack) (by region))
  have front : Copy heap out (r 4 - 304#64) (r 4 - 304#64) 24 :=
    changes_copy stores (by simpa using by region)
  have back : Copy heap out (r 4 - 272#64) (r 4 - 272#64) 208 :=
    changes_copy stores (by simpa using by region)
  exact ⟨s.still site owns rfl rfl (by decide) fits env (step.parts (by simpa using by region)),
    ⟨by x_fact, by x_fact, by x_fact, value, by x_fact⟩,
    copy_trans (changes_copy stores (by simpa using by region)) same⟩

/-- The code has chosen the end of the next batch, or there are no more items. -/
def ItemsTurned (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size n : Nat) (bs : List UInt8) (d : Word)
    (c : Nat) (xs : List (CountedList UInt8)) (k : Nat) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧ Forward t.regs ∧
  ((n ≤ xs.length ∧ t.pc = coreAMD64ReadTxBase + 2261#64 ∧ t.mem = heap) ∨
  ∃ next, t.pc = coreAMD64ReadTxBase + 1223#64 ∧ xs.length < next ∧ next ≤ n ∧
    (next = xs.length + 208333 ∨ next = n ∧ n ≤ xs.length + 208333) ∧
    ItemsAt p lib H fs kind v l r m a b h size n next bs d xs.length c xs k rest t.mem)

set_option maxRecDepth 65536 in
/-- The end of a batch. -/
theorem itemTurn (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m) (limit : n ≤ sizeLimit)
    (short : bs.length ≤ streamLimit)
    (s : ItemsAt p lib H fs kind v l r m a b h size n xs.length bs d xs.length c xs k rest heap)
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1968#64, u, g, heap, fs⟩
      (ItemsTurned p lib H fs kind v l r m a b h size n bs d c xs k rest heap) := by
  have env := s.rows.env
  have stack := site.stack
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have less := s.rows.progress.less
  have ⟨pair, item, input, goalSlot, count⟩ := s.slots
  have small := limit
  unfold sizeLimit at small
  unfold streamLimit at short
  have code' := code .readTx
  x_run code'
  rw [toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun all => ?_) fun left => ?_
  · exact .done ⟨rfl, by x_fact, by simpa [Forward, put] using df, .inl ⟨all, rfl, rfl⟩⟩
  have choice : (if (BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 xs.length + 208333#64).toNat
      then BitVec.ofNat 64 n else BitVec.ofNat 64 xs.length + 208333#64) =
      BitVec.ofNat 64 (min (xs.length + 208333) n) := by
    have sum : BitVec.ofNat 64 xs.length + 208333#64 = BitVec.ofNat 64 (xs.length + 208333) :=
      (BitVec.ofNat_add _ _).symm
    rw [sum, toNat_small (by omega), toNat_small (by omega)]
    split <;> congr 1 <;> omega
  x_run code'
  rw [choice] at env ⊢
  obtain ⟨next, eq⟩ : ∃ next, next = min (xs.length + 208333) n := ⟨_, rfl⟩
  rw [← eq] at env ⊢
  refine leads_branch (fun _ => ?_) fun large => absurd (by rw [toNat_small (by omega)]; omega)
    large
  refine leads_pause (known := fun out => Changes [(r 4 - 280#64, 8)] heap out ∧
    readLE out (r 4 - 280#64) 8 = BitVec.ofNat 64 next ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, env⟩ fun m1 ⟨stores, slot, env⟩ => ?_
  exact .done ⟨rfl, by x_fact, by simpa [Forward, put] using df,
    .inr ⟨next, rfl, by omega, by omega, by omega,
      s.turn site owns le_rfl env stores slot⟩⟩

set_option maxRecDepth 65536 in
/-- The rest of the batches. The next one ends with the item `goal`. -/
theorem itemBatches (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m) (whole : Room H m all)
    (enough : 2 * bs.length + 100 + scriptRoom ≤ all) (short : bs.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (rows : RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 n bs d
      xs.length c xs k rest heap)
    {e : Word} (slots : ItemSlots r h e goal n heap)
    (same : Copy m heap (r 4 - 256#64) (r 4 - 256#64) 192)
    (paid : c + rest.length ≤ bs.length + xs.length / 100) (more : xs.length < goal)
    (few : goal ≤ n) (step : goal = xs.length + 208333 ∨ goal = n ∧ n ≤ xs.length + 208333)
    (u4 : u 4 = r 4 - 312#64) (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1223#64, u, g, heap, fs⟩
      (ItemsRead p lib H fs kind v l r m a b h size n bs) := by
  obtain ⟨gap, dist⟩ : ∃ gap, n = xs.length + gap := ⟨n - xs.length, by omega⟩
  induction gap using Nat.strong_induction_on generalizing xs k rest c d e u g heap goal with
  | _ gap ih => ?_
  have less := rows.progress.less
  unfold streamLimit at short
  unfold sizeLimit at limit
  have ask : units (24 * goal) = (24 * goal + 8191) / 65536 + 1 := rfl
  refine (itemReserve site owns rows slots same more (by unfold largeLimit; omega)
    (whole.after rows.since (by omega)) u4 df).bind fun t done => ?_
  obtain ⟨pc, u1, g1, m1, f1⟩ := t
  obtain ⟨e, s1, at_, fs1, u41, df1⟩ := done
  dsimp only at s1 at_ fs1 u41 df1
  subst at_ fs1
  refine (itemBatch (most := c + units (24 * goal) + rest.length) site owns whole (by omega) le_rfl
    few s1 le_rfl more u41 df1).bind fun t done => ?_
  obtain ⟨pc, u2, g2, m2, f2⟩ := t
  rcases done with ⟨ys, j, rest2, c2, s2, count, paid2, at_, fs2, u42, df2⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at s2 at_ fs2 u42 df2
  subst at_ fs2 count
  have less2 := s2.rows.progress.less
  have total := s2.rows.progress.count
  refine (itemTurn site owns limit short s2 u42 df2).bind fun t done => ?_
  obtain ⟨pc, u3, g3, m3, f3⟩ := t
  obtain ⟨fs3, u43, df3, done⟩ := done
  dsimp only at fs3 u43 df3 done
  subst fs3
  rcases done with ⟨all, at_, eq⟩ | ⟨next, at_, later, few', step', s3⟩
  · subst at_ eq
    obtain rfl : j = 0 := by omega
    exact .done (.inl ⟨_, _, _, _, s2.rows, s2.same, s2.slots.pair, by omega, rfl, rfl, u43,
      df3⟩)
  · subst at_
    have big : ys.length = xs.length + 208333 := by omega
    exact ih (n - ys.length) (by omega) s3.rows s3.slots s3.same (by omega) later few' step' u43
      df3 (by omega)

end BtcLean.Impl.ISA.X86.Parse
