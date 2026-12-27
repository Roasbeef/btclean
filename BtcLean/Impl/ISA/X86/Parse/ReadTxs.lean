import BtcLean.Impl.ISA.RV64.Parse.ReadTxs
import BtcLean.Impl.ISA.X86.Parse.ReadCompact
import BtcLean.Impl.ISA.X86.Parse.RefBatches
import BtcLean.Impl.ISA.X86.Parse.RowsDone

/-!
  # Core's reader of a block's transactions on x86-64

  Checked claims:
  * `leads_readTxs`: `VectorFormatter::Unser` for shared pointers to transactions
    agrees with the decoder of the specification. After success the vector
    represents the transactions, and after a failure the function has thrown.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since ofNat_zero taken_part)
open BtcLean.Impl.ISA.RV64.Parse (Made PairAt Room StreamAt WitnessAllowed cost counted_none
  counted_some readSize refLayout scriptRoom sizeLimit size_takes streamLimit tx_taken
  vectorLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h : Word}
  {size n c : Nat} {bs tail : List UInt8} {x : UInt64} {m heap : Memory}
  {r u : Nat → Word} {f : Flags}

/-- The outcome of the reader of the transactions. -/
abbrev TxsParsed (H : Heap (UserData p)) (r : Nat → Word) (f : Flags) (m : Memory)
    (fs a b h : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H 4 ⟨coreAMD64ReadTxsBase, r, f, m, fs⟩ a b size
    [(a, 32), (h, 24), (r 4 - 5016#64, 5024)] bs (Codec.decode (α := CountedList Tx) bs)
    fun y _ heap => Made H (vectorLayout refLayout) (H.taken m) h y.val heap

set_option maxRecDepth 65536 in
/-- The return. -/
theorem refsLeave (site : ReaderSite p r l a b h size 5016 5024 24)
    (from_ : readLE m (r 4) 8 = l) (found : readSize bs = some (x, tail))
    (less : tail.length < bs.length) (t : State)
    (s : RefsRead p lib H fs kind v l r m a b h size x.toNat tail t) :
    Leads p lib t (TxsParsed H r f m fs a b h size bs) := by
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
  have code' := code .readTxs
  x_run code'
  x_run code'
  exact parsed_back from_.symm (by x_fact) (by x_keeps) (by x_fact) decoded (by omega)
    (s.since.less (by unfold cost; omega)) s.feed (opened.made (by decide))

set_option maxRecDepth 65536 in
/-- The reader of the transactions. The vector is empty at the start. -/
theorem leads_readTxs (env : ParseHost p lib H fs kind v m)
    (site : ReaderSite p r l a b h size 5016 5024 24) (from_ : readLE m (r 4) 8 = l)
    (df : Forward r) (r6 : r 6 = h) (owns : ReaderOwns H r a b h size 5016 5024 24 m)
    (feed : StreamAt (user p) H a b size bs m) (pair : PairAt (user p) H (r 7) a m)
    (allow : WitnessAllowed (user p) (r 7) m)
    (first : readLE m h 8 = 0#64) (last : readLE m (h + 8#64) 8 = 0#64)
    (stop : readLE m (h + 16#64) 8 = 0#64)
    (room : Room H m (4 * bs.length + 200 + scriptRoom)) :
    Leads p lib ⟨coreAMD64ReadTxsBase, r, f, m, fs⟩ (TxsParsed H r f m fs a b h size bs) := by
  subst r6
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨_, value⟩ := known
  obtain ⟨flag, ptr, given, yes⟩ := allow.flag
  clear allow
  have apart := apart_fixed given.2 stack.write Part.refl Part.refl
  have code' := code .readTxs
  x_run code'
  x_run code'
  refine leads_pause (known := fun heap => ReaderFrame r v l heap ∧
    readLE heap (r 4 - 96#64) 8 = 2047592#64 ∧
    Changes [(r 4 - 5016#64, 5024)] m heap ∧ ParseHost p lib H fs kind v heap)
    ⟨by constructor <;> x_fact, by x_fact, by region, env⟩
    fun m1 ⟨frame, back, changes, env⟩ => ?_
  have now := Since.changes (H := H) changes (by simpa using owns.stack)
  have low := now.owned owns.stack
  have target := pair.target
  have ptr1 : readLE m1 (r 7) 8 = flag := by
    have same := now.copy (taken_part pair.taken (b := r 7) (k := 8) (by region))
      (by simpa using four.mono_right (by region))
    x_fact
  have yes1 : readLE m1 flag 1 = 1#64 := by x_fact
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
    or (fun none _ thrown => .inr ⟨counted_none tx_taken (short.trans (by decide)) none, thrown⟩)
    with x tail q m2 found less same step feed2 ⟨q0, limit⟩
  have frame : ReaderFrame r v l m2 := frame.copied (step.copy (taken_part low (by region))
    (by simpa using ⟨by region, by region⟩))
  have now' : Since H [] [(a, 32), (r 6, 24), (r 4 - 5016#64, 5024)] 0 m m1 :=
    now.parts (by simpa using .inr (.inr .refl))
  have header := step.copy taken (by simpa using ⟨by region, by region⟩)
  have ptr2 : readLE m2 (r 7) 8 = flag := by
    have again := step.copy (taken_part pairTaken (b := r 7) (k := 8) (by region))
      (by simpa using ⟨by region, by region⟩)
    x_fact
  have allow2 : WitnessAllowed (user p) (r 7) m2 :=
    ⟨flag, ptr2, given, (given.first same 1 (by decide)).trans yes1⟩
  have pair := pair.since step (by simpa using ⟨by region, by region⟩)
  have total := now'.trans step.free (by simp)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (.inl .refl), .inl (.inr (.inr (by region)))⟩)
  have started : RefsAt p lib H fs kind v l r m a b (r 6) size x.toNat tail 0#64 0 0 [] x.toNat
      tail m2 := by
    refine ⟨env, frame, feed2, pair, total, .empty, by x_fact, ?_, ?_, .nil, .start⟩
    · change readLE m2 (r 6 + 8#64) 8 = 0#64
      x_fact
    · change readLE m2 (r 6 + 16#64) 8 = 0#64
      x_fact
  have code' := env.code .readTxs
  x_run code' 203
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : x.toNat = 0 := by
      rw [show x.toNat = x.toBitVec.toNat from rfl, none]
      rfl
    refine refsLeave (kind := kind) (v := v) site from_ found (size_takes found) _
      (.inl ⟨0#64, 0, [], tail, ?_, by omega, rfl, rfl, by x_fact, by x_fact⟩)
    rw [zero] at started ⊢
    exact started
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => some (by
    apply BitVec.eq_of_toNat_eq
    exact zero)
  have next (goal : Nat) (more : 0 < goal) (few : goal ≤ x.toNat)
      (step : goal = 0 + 312500 ∨ goal = x.toNat ∧ x.toNat ≤ 0 + 312500)
      (w : Nat → Word) (g : Flags) (regs : RefRegs r (r 6) x.toNat goal w) :
      Leads p lib ⟨coreAMD64ReadTxsBase + 203#64, w, g, m2, fs⟩
        (RefsRead p lib H fs kind v l r m a b (r 6) size x.toNat tail) :=
    refBatches (xs := []) site owns (room.less (by omega : 4 * tail.length + 200 + scriptRoom ≤ _))
      le_rfl (by omega) limit started allow2 (by simp) (goal := goal) more few step regs
  have form : x.toBitVec = BitVec.ofNat 64 x.toNat :=
    BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec])
  by_cases few : x.toBitVec.toNat ≤ 312500
  · rw [ite_eq_left few]
    refine (next x.toNat pos le_rfl (.inr ⟨rfl, by change x.toBitVec.toNat ≤ _; omega⟩) _ _ ?_).bind
      (refsLeave site from_ found (size_takes found))
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
      by x_fact⟩
  · rw [ite_eq_right few]
    have large : 312500 ≤ x.toNat := by
      change 312500 ≤ x.toBitVec.toNat
      omega
    refine (next 312500 (by omega) large (.inl rfl) _ _ ?_).bind
      (refsLeave site from_ found (size_takes found))
    exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩

end BtcLean.Impl.ISA.X86.Parse
