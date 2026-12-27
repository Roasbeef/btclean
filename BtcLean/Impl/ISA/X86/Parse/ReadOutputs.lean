import BtcLean.Impl.ISA.X86.Parse.OutputBatches
import BtcLean.Impl.ISA.X86.Parse.RowsDone

/-!
  # Core's reader of outputs on x86-64

  Checked claims:
  * `leads_readOutputs`: `VectorFormatter::Unser` for `CTxOut` agrees with the
    decoder of the specification. After success the vector represents the
    outputs, and after a failure the function has thrown.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since ofNat_zero taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Made PairAt Room StreamAt cost counted_none counted_some
  outputLayout output_short readSize scriptRoom sizeLimit size_takes streamLimit vectorLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h : Word}
  {size n c : Nat} {bs tail : List UInt8} {x : UInt64} {m heap : Memory}
  {r u : Nat → Word} {f : Flags}

/-- The outcome of the reader of outputs. -/
abbrev OutputsParsed (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (m : Memory)
    (fs a b h : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H 3 ⟨coreAMD64ReadOutputsBase, r, f, m, fs⟩ a b size
    [(a, 32), (h, 24), (r 4 - 4472#64, 4480)] bs (Codec.decode (α := CountedList TxOut) bs)
    fun y _ heap => Made H (vectorLayout outputLayout) (H.taken m) h y.val heap

/-- An output takes at least one byte. -/
theorem output_taken (x : TxOut) : Codec.encode x ≠ [] := fun none => by
  have := Codec.decode_encode x []
  rw [none, List.nil_append, output_short (by simp)] at this
  cases this

set_option maxRecDepth 65536 in
/-- The return. -/
theorem outputsLeave (site : ReaderSite p r l a b h size 4472 4480 24)
    (from_ : readLE m (r 4) 8 = l) (found : readSize bs = some (x, tail))
    (less : tail.length < bs.length) (t : State)
    (s : OutputsRead p lib H fs kind v l r m a b h size x.toNat tail t) :
    Leads p lib t (OutputsParsed H r f m fs a b h size bs) := by
  obtain ⟨pc, u, g, heap, seg⟩ := t
  rcases s with ⟨d, c, xs, rest, s, paid, at_, tls, u4, df⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨by rw [counted_some found, none]; rfl, thrown⟩)
  dsimp only at s at_ tls u4 df
  subst at_ seg
  obtain ⟨y, decoded, opened⟩ := s.done found
  have took := s.progress.less
  have count := s.progress.count
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := s.frame
  have ⟨_, value⟩ := known
  have code' := code .readOutputs
  x_run code'
  x_run code'
  exact parsed_back from_.symm (by x_fact) (by x_keeps) (by x_fact) decoded (by omega)
    (s.since.less (by unfold cost; omega)) s.feed (opened.made (by decide))

set_option maxRecDepth 65536 in
/-- The run behind the call that reads the size. -/
theorem outputsBody (site : ReaderSite p r l a b h size 4472 4480 24)
    (owns : ReaderOwns H r a b h size 4472 4480 24 m)
    (whole : Room H m (2 * tail.length + 100 + scriptRoom)) (short : tail.length ≤ streamLimit)
    (limit : n ≤ sizeLimit)
    (s : OutputsAt p lib H fs kind v l r m a b h size n tail 0#64 0 0 [] n tail heap)
    (u4 : u 4 = r 4 - 104#64) (u5 : u 5 = r 7) (u0 : u 0 = BitVec.ofNat 64 n) (u14 : u 14 = h)
    (u3 : u 3 = 125000#64) (u12 : u 12 = 14757395258967641293#64)
    (df : Forward u) (g : Flags) :
    Leads p lib ⟨coreAMD64ReadOutputsBase + 121#64, u, g, heap, fs⟩
      (OutputsRead p lib H fs kind v l r m a b h size n tail) := by
  have env := s.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have small : n ≤ 33554432 := limit
  have code' := code .readOutputs
  x_run code' 144
  rw [toNat_small (by omega)]
  refine leads_branch (fun none => ?_) fun some => ?_
  · obtain rfl : n = 0 := ofNat_zero (by omega) none
    exact .done (.inl ⟨0#64, 0, [], tail, s, by omega, rfl, rfl, by x_fact, by x_fact⟩)
  have pos : 0 < n := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
  x_run code' 144
  have next (goal : Nat) (more : 0 < goal) (few : goal ≤ n)
      (step : goal = 0 + 125000 ∨ goal = n ∧ n ≤ 0 + 125000)
      (w : Nat → Word) (g : Flags) (regs : OutputRegs r h n goal w) :
      Leads p lib ⟨coreAMD64ReadOutputsBase + 144#64, w, g, heap, fs⟩
        (OutputsRead p lib H fs kind v l r m a b h size n tail) :=
    outputBatches (xs := []) site owns whole le_rfl short limit s (by simp) (goal := goal) more few
      step regs
  by_cases few : n ≤ 125000
  · rw [ite_eq_left few]
    exact next n pos le_rfl (.inr ⟨rfl, by omega⟩) _ _
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
  · rw [ite_eq_right few]
    exact next 125000 (by omega) (by omega) (.inl rfl) _ _
      ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The reader of the outputs. The vector is empty at the start. -/
theorem leads_readOutputs (env : ParseHost p lib H fs kind v m)
    (site : ReaderSite p r l a b h size 4472 4480 24) (from_ : readLE m (r 4) 8 = l)
    (df : Forward r) (r6 : r 6 = h) (owns : ReaderOwns H r a b h size 4472 4480 24 m)
    (feed : StreamAt (user p) H a b size bs m) (pair : PairAt (user p) H (r 7) a m)
    (first : readLE m h 8 = 0#64) (last : readLE m (h + 8#64) 8 = 0#64)
    (stop : readLE m (h + 16#64) 8 = 0#64)
    (room : Room H m (2 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadOutputsBase, r, f, m, fs⟩
      (OutputsParsed H r f m fs a b h size bs) := by
  subst r6
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  have code' := code .readOutputs
  x_run code'
  x_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v l heap ∧
    readLE heap (r 4 - 112#64) 8 = 2142249#64 ∧
    Changes [(r 4 - 4472#64, 4480)] m heap ∧ ParseHost p lib H fs kind v heap)
    ⟨by constructor <;> x_fact, by x_fact, by region, env⟩
    fun m1 ⟨frame, back, changes, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using owns.stack)
  have low := now.owned owns.stack
  have target := pair.target
  have pair := pair.since now (by simpa using four)
  have feed := feed.since now (by simpa using one) (by simpa using two)
  have header := now.copy owns.object (by simpa using three)
  have first : readLE m1 (r 6) 8 = 0#64 := by x_fact
  have last : readLE m1 (r 6 + 8#64) 8 = 0#64 := by x_fact
  have stop : readLE m1 (r 6 + 16#64) 8 = 0#64 := by x_fact
  have taken := now.owned owns.object
  have ⟨pairShown, pairTaken, _⟩ := pair
  have short : bs.length ≤ streamLimit := feed.short
  x_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed)
    (stackTaken := taken_part low (by x_side))
    (room := (room.still now).less (by unfold scriptRoom; omega)))
    or (fun none _ thrown =>
      .inr ⟨counted_none output_taken (short.trans (by decide)) none, thrown⟩)
    with x tail q m2 found less same step feed2 ⟨q0, limit⟩
  have frame : ReaderFrame r v l m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  have now' : Since H [] [(a, 32), (r 6, 24), (r 4 - 4472#64, 4480)] 0 m m1 :=
    now.parts (by simpa using .inr (.inr .refl))
  have header := step.copy taken (by simpa using ⟨by region, by region⟩)
  have pair := pair.since step (by simpa using ⟨by region, by region⟩)
  have total := now'.trans step.free (by simp)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (.inl .refl), .inl (.inr (.inr (by region)))⟩)
  have started : OutputsAt p lib H fs kind v l r m a b (r 6) size x.toNat tail 0#64 0 0 [] x.toNat
      tail m2 := by
    refine ⟨env, frame, feed2, pair, total, .empty, by x_fact, ?_, ?_, .nil, .start⟩
    · change readLE m2 (r 6 + 8#64) 8 = 0#64
      x_fact
    · change readLE m2 (r 6 + 16#64) 8 = 0#64
      x_fact
  exact (outputsBody site owns (room.less (by omega)) (by omega) limit started (by x_fact)
    (by x_fact) (by rw [q0]; exact BitVec.eq_of_toNat_eq (by simp)) (by x_fact) (by x_fact)
    (by x_fact) (by x_fact) _).bind (outputsLeave site from_ found (size_takes found))

end BtcLean.Impl.ISA.X86.Parse
