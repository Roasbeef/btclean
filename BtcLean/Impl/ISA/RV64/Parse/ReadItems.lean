import BtcLean.Impl.ISA.RV64.Parse.ItemBatches
import BtcLean.Impl.ISA.RV64.Parse.RowsDone

/-!
  # The witness stack of one input in Core on RV64

  Checked claims:
  * `readItems`: the code reads a witness stack as the decoder of the
    specification does, or throws if the decoder refuses it.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h : Word}
  {size n : Nat} {bs tail : List UInt8} {x : UInt64} {m heap : Memory} {r u : Nat → Word}

/-- A witness stack is a vector of items. -/
abbrev stackLayout : RowLayout (List (CountedList UInt8)) := vectorLayout itemLayout

/-- The outcome for one witness stack. The locals of the function keep their
values. -/
def StackRead (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ (y : CountedList (CountedList UInt8)) (rest : List UInt8), Codec.decode bs = some (y, rest) ∧
    rest.length < bs.length ∧ ParseHost p lib H cell kind v t.mem ∧ ReaderFrame r v t.mem ∧
    StreamAt p H a b size rest t.mem ∧ PairAt p H (r 10) a t.mem ∧
    Since H [] [(a, 32), (h, 24), (r 2 - 4992#64, 4992)] (cost 3 bs rest) m t.mem ∧
    Copy m t.mem (r 2 - 344#64) (r 2 - 344#64) 224 ∧
    Made H stackLayout (H.taken m) h y.val t.mem ∧ t.pc = coreRV64ReadTxBase + 1538#64 ∧
    t.regs 2 = r 2 - 368#64 ∧ t.regs 22 = r 10 ∧ Keeps [3, 4] t.regs r) ∨
  (Codec.decode (α := CountedList (CountedList UInt8)) bs = none ∧ Thrown t)

/-- An item takes at least one byte. -/
theorem item_taken (x : CountedList UInt8) : Codec.encode x ≠ [] := fun none => by
  have := Codec.decode_encode x []
  rw [none, List.nil_append] at this
  cases this

/-- The end of the loops. -/
theorem itemsDone (found : readSize bs = some (x, tail)) (t : State)
    (s : ItemsRead p lib H cell kind v r m a b h size x.toNat tail t) :
    StackRead p lib H cell kind v r m a b h size bs t := by
  rcases s with ⟨d, c, xs, rest, s, same, paid, at_, u2, u22, kept⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨by rw [counted_some found, none]; rfl, thrown⟩
  obtain ⟨y, decoded, opened⟩ := s.done found
  have took := s.progress.less
  have count := s.progress.count
  have less := size_takes found
  exact .inl ⟨y, rest, decoded, by omega, s.env, s.frame, s.feed, s.pair,
    s.since.less (by unfold cost; omega), same,
    opened.made (by decide), at_, u2, u22, kept⟩

set_option maxRecDepth 65536 in
/-- The run behind the call that reads the number of items. -/
theorem itemsChoose (site : ReaderSite p r a b h size 4992 24)
    (owns : ReaderOwns H r a b h size 4992 24 m)
    (whole : Room H m (2 * tail.length + 100 + scriptRoom)) (short : tail.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : RowsLoop p lib H cell kind v itemLayout r m a b h size 4872 4992 1 n tail 0#64 0 0 [] n
      tail heap) (same : Copy m heap (r 2 - 344#64) (r 2 - 344#64) 224)
    (u2 : u 2 = r 2 - 368#64) (u22 : u 22 = r 10) (u24 : u 24 = h - 80#64)
    (u10 : u 10 = BitVec.ofNat 64 n) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 788#64, u, heap⟩
      (ItemsRead p lib H cell kind v r m a b h size n tail) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have small : n ≤ 33554432 := limit
  have stack := site.stack
  have code' := code .readTx
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 360#64, 8)] heap out ∧
    readLE out (r 2 - 360#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, env⟩ fun m1 ⟨stores, count, env⟩ => ?_
  have used := s.since.owned owns.stack
  have step := Since.changes (H := H) stores (by simpa using taken_part used (by region))
  have s := s.still site owns rfl (by decide) le_rfl env (step.parts (by simpa using by region))
  have same := copy_keep same stores (by simpa using by region)
  refine leads_branch (fun none => ?_) fun some => ?_
  · obtain rfl : n = 0 := ofNat_zero (by omega) none
    exact .done (.inl ⟨0#64, 0, [], tail, s, same, by omega, rfl, u2, u22, kept⟩)
  have pos : 0 < n := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
  have code' := env.code .readTx
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_pause (known := fun out => Changes [(r 2 - 368#64, 8)] m1 out ∧
    readLE out (r 2 - 368#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, env⟩ fun m2 ⟨stores, slot, env⟩ => ?_
  have used := s.since.owned owns.stack
  have step := Since.changes (H := H) stores (by simpa using taken_part used (by region))
  have s := s.still site owns rfl (by decide) le_rfl env (step.parts (by simpa using by region))
  have same := copy_keep same stores (by simpa using by region)
  have count : readLE m2 (r 2 - 360#64) 8 = BitVec.ofNat 64 n := by rv_fact
  have s : ItemsAt p lib H cell kind v r m a b h size n n tail 0#64 0 0 [] n tail m2 :=
    ⟨s, slot, count, same⟩
  have code' := env.code .readTx
  refine leads_branch (fun few => ?_) fun many => ?_
  · rv_run code' 822
    refine itemBatches (xs := []) site owns whole le_rfl short limit s (by simp) (goal := n)
      (by simpa) le_rfl (.inr ⟨rfl, by simp; omega⟩) ?_
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  · rv_run code' 822
    refine leads_pause (known := fun out => Changes [(r 2 - 368#64, 8)] m2 out ∧
      readLE out (r 2 - 368#64) 8 = BitVec.ofNat 64 208333 ∧ ParseHost p lib H cell kind v out)
      ⟨by region, by rv_fact, env⟩ fun m3 ⟨stores, slot, env⟩ => ?_
    refine itemBatches (xs := []) site owns whole le_rfl short limit
      (s.turn site owns le_rfl env stores slot) (by simp) (goal := 208333) (by simp) (by omega)
      (.inl (by simp)) ?_
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The reader of one witness stack. The vector of items is empty at the start,
and the function has its saved registers and its other locals on the stack. -/
theorem readItems (env : ParseHost p lib H cell kind v m)
    (site : ReaderSite p r a b h size 4992 24) (owns : ReaderOwns H r a b h size 4992 24 m)
    (frame : ReaderFrame r v m) (feed : StreamAt p H a b size bs m)
    (pair : PairAt p H (r 10) a m) (first : readLE m h 8 = 0#64)
    (last : readLE m (h + 8#64) 8 = 0#64) (stop : readLE m (h + 16#64) 8 = 0#64)
    (room : Room H m (2 * bs.length + 100 + scriptRoom)) (u2 : u 2 = r 2 - 368#64)
    (u22 : u 22 = r 10) (u24 : u 24 = h - 80#64) (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadTxBase + 780#64, u, m⟩
      (StackRead p lib H cell kind v r m a b h size bs) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairShown, pairTaken, target⟩ := pair
  have short : bs.length ≤ streamLimit := feed.short
  have code' := code .readTx
  rv_run code'
  rv_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part owns.stack (by rv_side))
    (room := room.less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inr ⟨counted_none item_taken (short.trans (by decide)) none, thrown⟩)
    with x tail q m2 found less same step feed2 ⟨q10, limit⟩
  have head := step.copy owns.object (by simpa using ⟨by region, by region⟩)
  have step : Since H [] [(a, 32), (h, 24), (r 2 - 4992#64, 4624)] 0 m m2 :=
    step.free.parts (by simpa using ⟨.inl .refl, .inr (.inr (by region))⟩)
  have frame : ReaderFrame r v m2 := frame.copied (step.copy (taken_part owns.stack (by region))
    (by simpa using ⟨by region, by region, by region⟩))
  have locals := step.copy (taken_part owns.stack (b := r 2 - 344#64) (k := 224) (by region))
    (by simpa using ⟨by region, by region, by region⟩)
  have started : RowsLoop p lib H cell kind v itemLayout r m a b h size 4872 4992 1 x.toNat
      tail 0#64 0 0 [] x.toNat tail m2 := by
    refine ⟨env, frame, feed2, pair.since step (by simpa using ⟨by region, by region, by region⟩),
      step.parts (by simpa using ⟨.inl .refl, .inr (.inl .refl), .inr (.inr (by region))⟩),
      .empty, ?_, ?_, ?_, .nil, .start⟩
    · rv_fact
    · change readLE m2 (h + 8#64) 8 = 0#64
      rv_fact
    · change readLE m2 (h + 16#64) 8 = 0#64
      rv_fact
  exact (itemsChoose site owns (room.less (by omega)) (by omega) limit started locals (by rv_fact)
    (by rv_fact) (by rv_fact) (by rw [q10]; exact BitVec.eq_of_toNat_eq (by simp))
    (by rv_keeps)).bind fun t done => .done (itemsDone found t done)

end BtcLean.Impl.ISA.RV64.Parse
