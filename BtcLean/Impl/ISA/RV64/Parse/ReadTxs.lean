import BtcLean.Impl.ISA.RV64.Parse.RefBatches
import BtcLean.Impl.ISA.RV64.Parse.RowsDone

/-!
  # Core's reader of a block's transactions on RV64

  Checked claims:
  * `leads_readTxs`: `VectorFormatter::Unser` for shared pointers to transactions
    agrees with the decoder of the specification. After success the vector
    represents the transactions, and after a failure the function has thrown.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h : Word}
  {size n c : Nat} {bs tail : List UInt8} {x : UInt64} {m heap : Memory}
  {r u : Nat → Word}

/-- The outcome of the reader of the transactions. -/
abbrev TxsParsed (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (a b h : Word) (size : Nat)
    (bs : List UInt8) : State → Prop :=
  Parsed H 4 ⟨coreRV64ReadTxsBase, r, m⟩ a b size
    [(a, 32), (h, 24), (r 2 - 5120#64, 5120)] bs (Codec.decode (α := CountedList Tx) bs)
    fun y _ heap => Made H (vectorLayout refLayout) (H.taken m) h y.val heap

/-- A transaction takes at least one byte. -/
theorem tx_taken (x : Tx) : Codec.encode x ≠ [] := fun none => by
  have := tx_size x
  rw [none] at this
  exact absurd this (by decide)

set_option maxRecDepth 65536 in
/-- The return. -/
theorem refsLeave (site : ReaderSite p r a b h size 5120 24) (found : readSize bs = some (x, tail))
    (less : tail.length < bs.length) (t : State)
    (s : RefsRead p lib H cell kind v r m a b h size x.toNat tail t) :
    Leads p lib t (TxsParsed H r m a b h size bs) := by
  obtain ⟨pc, u, heap⟩ := t
  rcases s with ⟨d, c, xs, rest, s, paid, at_, u2, u24, kept⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨by rw [counted_some found, none]; rfl, thrown⟩)
  dsimp only at s at_ u2 u24 kept
  subst at_
  obtain ⟨y, decoded, opened⟩ := s.done found
  have took := s.progress.less
  have count := s.progress.count
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := s.frame
  have ⟨_, value⟩ := known
  have code' := code .readTxs
  rv_run code'
  rv_run code'
  exact parsed_back link rfl (by simp only [↓readPut]) (by rv_keeps) decoded (by omega)
    (s.since.less (by unfold cost; omega)) s.feed (opened.made (by decide))

set_option maxRecDepth 65536 in
/-- The run behind the call that reads the number. -/
theorem refsBody (site : ReaderSite p r a b h size 5120 24)
    (owns : ReaderOwns H r a b h size 5120 24 m)
    (whole : Room H m (4 * tail.length + 200 + scriptRoom)) (short : tail.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : RefsAt p lib H cell kind v r m a b h size n tail 0#64 0 0 [] n tail heap)
    (allow : WitnessAllowed p (r 10) heap)
    (u2 : u 2 = r 2 - 128#64) (u9 : u 9 = h) (u10 : u 10 = BitVec.ofNat 64 n) (u20 : u 20 = r 10)
    (u24 : u 24 = cell) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxsBase + 118#64, u, heap⟩
      (RefsRead p lib H cell kind v r m a b h size n tail) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have small : n ≤ 33554432 := limit
  have code' := code .readTxs
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · obtain rfl : n = 0 := ofNat_zero (by omega) none
    exact .done (.inl ⟨0#64, 0, [], tail, s, by omega, rfl, by rv_fact, by rv_fact,
      by dsimp only; rv_keeps⟩)
  have pos : 0 < n := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun large => ?_) fun few => ?_
  · rv_run code' 152
    refine refBatches (xs := []) site owns whole le_rfl short limit s allow (by simp)
      (goal := 312500) (by simp) (by omega) (.inl (by simp)) ?_
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact; decide,
      by rv_fact, by rv_fact, by rv_keeps⟩
  · rv_run code' 152
    refine refBatches (xs := []) site owns whole le_rfl short limit s allow (by simp)
      (goal := n) (by simpa) le_rfl (.inr ⟨rfl, by simp; omega⟩) ?_
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact; decide,
      by rv_fact, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The reader of the transactions. The vector is empty at the start. -/
theorem leads_readTxs (env : ParseHost p lib H cell kind v m)
    (site : ReaderSite p r a b h size 5120 24) (r11 : r 11 = h)
    (owns : ReaderOwns H r a b h size 5120 24 m) (feed : StreamAt p H a b size bs m)
    (pair : PairAt p H (r 10) a m) (allow : WitnessAllowed p (r 10) m)
    (first : readLE m h 8 = 0#64) (last : readLE m (h + 8#64) 8 = 0#64)
    (stop : readLE m (h + 16#64) 8 = 0#64)
    (room : Room H m (4 * bs.length + 200 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadTxsBase, r, m⟩ (TxsParsed H r m a b h size bs) := by
  subst r11
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  obtain ⟨f, ptr, given, yes⟩ := allow.flag
  clear allow
  have ⟨flagShown, flagFixed⟩ := given
  have code' := code .readTxs
  rv_run code'
  rv_run code'
  have ⟨pairShown, pairTaken, target⟩ := pair
  refine leads_pause (known := fun heap => ReaderFrame r v heap ∧
    Changes [(r 2 - 5120#64, 5120)] m heap ∧ readLE heap (r 11) 8 = 0#64 ∧
    readLE heap (r 11 + 8#64) 8 = 0#64 ∧ readLE heap (r 11 + 16#64) 8 = 0#64 ∧
    readLE heap (r 10) 8 = f ∧ readLE heap f 1 = 1#64 ∧ ParseHost p lib H cell kind v heap)
    ⟨by constructor <;> rv_fact, by region, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, env⟩
    fun m1 ⟨frame, changes, first, last, stop, ptr1, yes1, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using owns.stack)
  have low := now.owned owns.stack
  have pair := pair.since now (by simpa using four)
  have feed := feed.since now (by simpa using one) (by simpa using two)
  have taken := now.owned owns.object
  have ⟨pairShown, pairTaken, target⟩ := pair
  have short : bs.length ≤ streamLimit := feed.short
  have keep := env.host.keep
  rv_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part low (by rv_side))
    (room := (room.still now).less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inr ⟨counted_none tx_taken (short.trans (by decide)) none, thrown⟩)
    with x tail q m2 found less same step feed2 ⟨q10, limit⟩
  have frame : ReaderFrame r v m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  have now' : Since H [] [(a, 32), (r 11, 24), (r 2 - 5120#64, 5120)] 0 m m1 :=
    now.parts (by simpa using .inr (.inr .refl))
  have kept := step.copy taken (by simpa using ⟨by region, by region⟩)
  have ptr2 : readLE m2 (r 10) 8 = f := by
    have := step.copy (taken_part pairTaken (b := r 10) (k := 8) (by region))
      (by simpa using ⟨by region, by region⟩)
    clear kept changes
    rv_fact
  have allow2 : WitnessAllowed p (r 10) m2 :=
    ⟨f, ptr2, given, (given.first same 1 (by decide)).trans yes1⟩
  have pair := pair.since step (by simpa using ⟨by region, by region⟩)
  have total :=
    now'.inside step.free (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (by region))⟩)
  have started : RefsAt p lib H cell kind v r m a b (r 11) size x.toNat tail 0#64 0 0 [] x.toNat
      tail m2 := by
    refine ⟨env, frame, feed2, pair, total, .empty, by rv_fact, ?_, ?_, .nil, .start⟩
    · change readLE m2 (r 11 + 8#64) 8 = 0#64
      rv_fact
    · change readLE m2 (r 11 + 16#64) 8 = 0#64
      rv_fact
  exact (refsBody site owns (room.less (by omega)) (by omega) limit started allow2 (by rv_fact)
    (by rv_fact) (by rw [q10]; exact BitVec.eq_of_toNat_eq (by simp)) (by rv_fact) (by rv_fact)
    (by rv_keeps)).bind (refsLeave site found (size_takes found))

end BtcLean.Impl.ISA.RV64.Parse
