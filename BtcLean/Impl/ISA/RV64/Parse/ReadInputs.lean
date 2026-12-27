import BtcLean.Impl.ISA.RV64.Parse.InputBatches
import BtcLean.Impl.ISA.RV64.Parse.ReadOutputs

/-!
  # Core's reader of inputs on RV64

  Checked claims:
  * `leads_readInputs`: `VectorFormatter::Unser` for `CTxIn` agrees with the
    decoder of the specification. After success the vector represents the
    inputs, and after a failure the function has thrown.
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

/-- The outcome of the reader of inputs. -/
abbrev InputsParsed (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (a b h : Word) (size : Nat)
    (bs : List UInt8) : State → Prop :=
  Parsed H 3 ⟨coreRV64ReadInputsBase, r, m⟩ a b size
    [(a, 32), (h, 24), (r 2 - 4624#64, 4624)] bs (Codec.decode (α := CountedList TxIn) bs)
    fun y _ heap => ∃ d, OpenVector H inputLayout m h d y.val heap

/-- An input takes at least one byte. -/
theorem input_taken (x : TxIn) : Codec.encode x ≠ [] := fun none => by
  have := Codec.decode_encode x []
  rw [none, List.nil_append, input_none (.inl (by simp)) (by simp)] at this
  cases this

set_option maxRecDepth 65536 in
/-- The return. -/
theorem inputsLeave (site : ReaderSite p r a b h size 4624 24)
    (found : readSize bs = some (x, tail))
    (less : tail.length < bs.length) (t : State)
    (s : InputsRead p lib H cell kind v r m a b h size x.toNat tail t) :
    Leads p lib t (InputsParsed H r m a b h size bs) := by
  obtain ⟨pc, u, heap⟩ := t
  rcases s with ⟨d, c, xs, rest, s, paid, at_, u2, kept⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨by rw [counted_some found, none]; rfl, thrown⟩)
  dsimp only at s at_ u2 kept
  subst at_
  obtain ⟨y, decoded, opened⟩ := s.1.done found
  have took := s.1.progress.less
  have count := s.1.progress.count
  have env := s.1.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := s.1.frame
  have ⟨_, value⟩ := known
  have code' := code .readInputs
  rv_run code'
  rv_run code'
  exact parsed_back link rfl (by simp only [↓readPut]) (by rv_keeps) decoded (by omega)
    (s.1.since.less (by unfold cost; omega)) s.1.feed ⟨d, opened⟩

set_option maxRecDepth 65536 in
/-- The choice of the first batch. The number of inputs is on the stack. -/
theorem inputsChoose (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m)
    (whole : Room H m (2 * tail.length + 100 + scriptRoom)) (short : tail.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : InputsAt p lib H cell kind v r m a b h size n tail 0#64 0 0 [] n tail heap)
    (u2 : u 2 = r 2 - 176#64) (u8 : u 8 = h) (u9 : u 9 = r 10) (u10 : u 10 = BitVec.ofNat 64 n)
    (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadInputsBase + 156#64, u, heap⟩
      (InputsRead p lib H cell kind v r m a b h size n tail) := by
  have env := s.1.env
  have ⟨host, fail, heaps, code, known, rows, most, _, _⟩ := env
  have ⟨⟨shown', fixed', inverse⟩, _, _⟩ := rows.words
  have ⟨⟨shown, fixed, value⟩, _, _⟩ := most.words
  have small : n ≤ 33554432 := limit
  have stack := site.stack
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun none => ?_) fun some => ?_
  · obtain rfl : n = 0 := ofNat_zero (by omega) none
    exact .done (.inl ⟨0#64, 0, [], tail, s, by omega, rfl, by rv_fact, by dsimp only; rv_keeps⟩)
  have pos : 0 < n := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
  rv_run code'
  rw [toNat_small (by omega)]
  refine leads_branch (fun large => ?_) fun few => ?_
  · rv_run code' 182
    refine inputBatches (xs := []) site owns whole le_rfl short limit s (by simp) (goal := 48076)
      (by simp)
      (by omega) (.inl (by simp)) ?_
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩
  · rv_run code' 182
    refine inputBatches (xs := []) site owns whole le_rfl short limit s (by simp) (goal := n)
      (by simpa)
      le_rfl (.inr ⟨rfl, by simp; omega⟩) ?_
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- The run behind the call that reads the size. -/
theorem inputsBody (site : ReaderSite p r a b h size 4624 24)
    (owns : ReaderOwns H r a b h size 4624 24 m)
    (whole : Room H m (2 * tail.length + 100 + scriptRoom)) (short : tail.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : RowsLoop p lib H cell kind v inputLayout r m a b h size 4504 4624 41 n tail 0#64 0 0 [] n
      tail heap)
    (u2 : u 2 = r 2 - 176#64) (u8 : u 8 = h) (u9 : u 9 = r 10) (u10 : u 10 = BitVec.ofNat 64 n)
    (kept : Keeps [3, 4] u r) :
    Leads p lib ⟨coreRV64ReadInputsBase + 154#64, u, heap⟩
      (InputsRead p lib H cell kind v r m a b h size n tail) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, rows, most, _, _⟩ := env
  have ⟨⟨shown', fixed', inverse⟩, _, _⟩ := rows.words
  have ⟨⟨shown, fixed, value⟩, _, _⟩ := most.words
  have small : n ≤ 33554432 := limit
  have stack := site.stack
  have code' := code .readInputs
  rv_run code' 156
  refine leads_pause (known := fun out => Changes [(r 2 - 152#64, 8)] heap out ∧
    readLE out (r 2 - 152#64) 8 = BitVec.ofNat 64 n ∧ ParseHost p lib H cell kind v out)
    ⟨by region, by rv_fact, env⟩ fun m1 ⟨stores, count, env⟩ => ?_
  have step := Since.changes (H := H) stores (by
    simpa using taken_part (s.since.owned owns.stack) (by region))
  have s : InputsAt p lib H cell kind v r m a b h size n tail 0#64 0 0 [] n tail m1 :=
    ⟨s.still site owns rfl (by decide) le_rfl env (step.parts (by simpa using by region)), count⟩
  exact inputsChoose site owns whole short limit s (by rv_fact) (by rv_fact) (by rv_fact)
    (by rv_fact)
    (by rv_keeps)

set_option maxRecDepth 65536 in
/-- The reader of the inputs. The vector is empty at the start. -/
theorem leads_readInputs (env : ParseHost p lib H cell kind v m)
    (site : ReaderSite p r a b h size 4624 24) (r11 : r 11 = h)
    (owns : ReaderOwns H r a b h size 4624 24 m) (feed : StreamAt p H a b size bs m)
    (pair : PairAt p H (r 10) a m) (first : readLE m h 8 = 0#64)
    (last : readLE m (h + 8#64) 8 = 0#64) (stop : readLE m (h + 16#64) 8 = 0#64)
    (room : Room H m (2 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadInputsBase, r, m⟩ (InputsParsed H r m a b h size bs) := by
  subst r11
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  have code' := code .readInputs
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v heap ∧
    Changes [(r 11, 24), (r 2 - 4624#64, 4624)] m heap ∧ readLE heap (r 11) 8 = 0#64 ∧
    readLE heap (r 11 + 8#64) 8 = 0#64 ∧ readLE heap (r 11 + 16#64) 8 = 0#64 ∧
    ParseHost p lib H cell kind v heap)
    ⟨by constructor <;> rv_fact, by region, by rv_fact, by rv_fact, by rv_fact, env⟩
    fun m1 ⟨frame, changes, first, last, stop, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using ⟨owns.object, owns.stack⟩)
  have low := now.owned owns.stack
  have pair := pair.since now (by simpa using ⟨seven, four⟩)
  have feed := feed.since now (by simpa using ⟨five, one⟩) (by simpa using ⟨six, two⟩)
  have taken := now.owned owns.object
  have ⟨pairShown, pairTaken, target⟩ := pair
  have short : bs.length ≤ streamLimit := feed.short
  rv_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part low (by rv_side))
    (room := (room.still now).less (by unfold scriptRoom; omega)))
    or (fun none _ thrown => .inr ⟨counted_none input_taken (short.trans (by decide)) none, thrown⟩)
    with x tail q m2 found less same step feed2 ⟨q10, limit⟩
  have frame : ReaderFrame r v m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  have now' : Since H [] [(a, 32), (r 11, 24), (r 2 - 4624#64, 4624)] 0 m m1 :=
    now.parts (by simpa using ⟨.inr (.inl .refl), .inr (.inr .refl)⟩)
  have same := step.copy taken (by simpa using ⟨by region, by region⟩)
  have pair := pair.since step (by simpa using ⟨by region, by region⟩)
  have total :=
    now'.inside step.free (by simpa [Covered] using ⟨.inl .refl, .inr (.inr (by region))⟩)
  have started : RowsLoop p lib H cell kind v inputLayout r m a b (r 11) size 4504 4624 41 x.toNat
      tail 0#64 0 0 [] x.toNat tail m2 := by
    refine ⟨env, frame, feed2, pair, total, .empty, by rv_fact, ?_, ?_, .nil, .start⟩
    · change readLE m2 (r 11 + 8#64) 8 = 0#64
      rv_fact
    · change readLE m2 (r 11 + 16#64) 8 = 0#64
      rv_fact
  exact (inputsBody site owns (room.less (by omega)) (by omega) limit started (by rv_fact)
    (by rv_fact) (by rv_fact) (by rw [q10]; exact BitVec.eq_of_toNat_eq (by simp))
    (by rv_keeps)).bind (inputsLeave site found (size_takes found))

end BtcLean.Impl.ISA.RV64.Parse
