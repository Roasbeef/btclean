import BtcLean.Impl.ISA.X86.Parse.ItemBatches
import BtcLean.Impl.ISA.X86.Parse.ReadCompact
import BtcLean.Impl.ISA.X86.Parse.RowsDone

/-!
  # The witness stack of one input in Core on x86-64

  Checked claims:
  * `readItems`: the code reads a witness stack as the decoder of the
    specification does, or throws if the decoder refuses it.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Since ofNat_zero taken_part copy_keep changes_copy changes_parts
copy_trans)
open BtcLean.Impl.ISA.RV64.Parse (Made PairAt Room StreamAt cost counted_none counted_some
  itemLayout readSize scriptRoom sizeLimit size_takes streamLimit vectorLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h : Word}
  {size n : Nat} {bs tail : List UInt8} {x : UInt64} {m heap : Memory} {r u : Nat → Word}
  {g : Flags}

/-- A witness stack is a vector of items. -/
abbrev stackLayout : BtcLean.Impl.ISA.RV64.Parse.RowLayout (List (CountedList UInt8)) :=
  vectorLayout itemLayout

/-- The outcome for one witness stack. The locals of the function keep their
values. -/
def StackRead (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs kind v l : Word)
    (r : Nat → Word) (m : Memory) (a b h : Word) (size : Nat) (bs : List UInt8) (t : State) :
    Prop :=
  (∃ (y : CountedList (CountedList UInt8)) (rest : List UInt8), Codec.decode bs = some (y, rest) ∧
    rest.length < bs.length ∧ ParseHost p lib H fs kind v t.mem ∧ ReaderFrame r v l t.mem ∧
    StreamAt (user p) H a b size rest t.mem ∧ PairAt (user p) H (r 7) a t.mem ∧
    Since H [] [(a, 32), (h, 24), (r 4 - 4824#64, 4832)] (cost 3 bs rest) m t.mem ∧
    Copy m t.mem (r 4 - 256#64) (r 4 - 256#64) 192 ∧ readLE t.mem (r 4 - 304#64) 8 = r 7 ∧
    Made H stackLayout (H.taken m) h y.val t.mem ∧ t.pc = coreAMD64ReadTxBase + 2261#64 ∧
    t.fsBase = fs ∧ t.regs 4 = r 4 - 312#64 ∧ Forward t.regs) ∨
  (Codec.decode (α := CountedList (CountedList UInt8)) bs = none ∧ Thrown t)

private theorem copy_slice {x : Word} {total : Nat} (h : Copy m heap x x total) (k count : Nat)
    (fits : k + count ≤ total) :
    Copy m heap (x + BitVec.ofNat 64 k) (x + BitVec.ofNat 64 k) count := fun i lt => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (k + i) (by omega)

/-- An item takes at least one byte. -/
theorem item_taken (x : CountedList UInt8) : Codec.encode x ≠ [] := fun none => by
  have := Codec.decode_encode x []
  rw [none, List.nil_append] at this
  cases this

/-- The end of the loops. -/
theorem itemsDone (found : readSize bs = some (x, tail)) (t : State)
    (s : ItemsRead p lib H fs kind v l r m a b h size x.toNat tail t) :
    StackRead p lib H fs kind v l r m a b h size bs t := by
  rcases s with ⟨d, c, xs, rest, s, same, argument, paid, at_, fs_, u4, df⟩ | ⟨none, thrown⟩
  swap
  · exact .inr ⟨by rw [counted_some found, none]; rfl, thrown⟩
  obtain ⟨y, decoded, opened⟩ := s.done found
  have took := s.progress.less
  have count := s.progress.count
  have less := size_takes found
  exact .inl ⟨y, rest, decoded, by omega, s.env, s.frame, s.feed, s.pair,
    s.since.less (by unfold cost; omega), same, argument, opened.made (by decide), at_, fs_, u4, df⟩

set_option maxRecDepth 65536 in
/-- The reader of one witness stack. The vector of items is empty at the start,
and the function has its arguments in its locals. -/
theorem readItems (env : ParseHost p lib H fs kind v m)
    (site : ReaderSite p r l a b h size 4824 4832 24)
    (owns : ReaderOwns H r a b h size 4824 4832 24 m)
    (frame : ReaderFrame r v l m) (feed : StreamAt (user p) H a b size bs m)
    (pair : PairAt (user p) H (r 7) a m) (argument : readLE m (r 4 - 304#64) 8 = r 7)
    (input : readLE m (r 4 - 288#64) 8 = h - 80#64) (first : readLE m h 8 = 0#64)
    (last : readLE m (h + 8#64) 8 = 0#64) (stop : readLE m (h + 16#64) 8 = 0#64)
    (room : Room H m (2 * bs.length + 100 + scriptRoom)) (u4 : u 4 = r 4 - 312#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1174#64, u, g, m, fs⟩
      (StackRead p lib H fs kind v l r m a b h size bs) := by
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨pairShown, pairTaken, target⟩ := pair
  have short : bs.length ≤ streamLimit := feed.short
  have low := owns.stack
  have code' := code .readTx
  x_run code'
  refine leads_pause (known := fun heap => readLE heap (r 4 - 320#64) 8 = 2144085#64 ∧
    Changes [(r 4 - 320#64, 8)] m heap ∧ ParseHost p lib H fs kind v heap)
    ⟨by x_fact, by region, env⟩ fun m1 ⟨back, changes, env⟩ => ?_
  have stored : Changes [(r 4 - 4824#64, 4832)] m m1 :=
    changes_parts changes (by simpa using by region)
  have now := Since.changes (H := H) stored (by simpa using low)
  have low' := now.owned owns.stack
  have pair' := pair.since now (by simpa using four)
  have feed' := feed.since now (by simpa using one) (by simpa using two)
  have ⟨_, pairTaken', target'⟩ := pair'
  have header := now.copy owns.object (by simpa using three)
  x_read (leads_readCompact (a := a) (b := b) (size := size) (bs := bs) (host := env.host)
    (fail := env.fail) (code := env.code) (feed := feed')
    (stackTaken := taken_part low' (by x_side))
    (room := (room.still now).less (by unfold scriptRoom; omega)))
    or (fun none _ thrown =>
      .inr ⟨counted_none item_taken (short.trans (by decide)) none, thrown⟩)
    with x tail q m2 found less same step feed2 ⟨q0, limit⟩
  have small : x.toNat ≤ 33554432 := limit
  have count : q 0 = BitVec.ofNat 64 x.toNat := by
    rw [q0]
    exact BitVec.eq_of_toNat_eq (by simp)
  have now' : Since H [] [(a, 32), (h, 24), (r 4 - 4824#64, 4832)] 0 m m1 :=
    now.parts (by simpa using .inr (.inr .refl))
  have total := now'.trans step.free (by simp)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (.inl .refl), .inl (.inr (.inr (by region)))⟩)
  have code' := env.code .readTx
  x_run code'
  have choice : (if x.toBitVec.toNat ≤ 208333 then x.toBitVec else 208333#64) =
      BitVec.ofNat 64 (min x.toNat 208333) := by
    change (if x.toNat ≤ 208333 then x.toBitVec else 208333#64) = _
    split
    · rw [Nat.min_eq_left (by assumption)]
      exact BitVec.eq_of_toNat_eq (by simp)
    · rw [Nat.min_eq_right (by omega)]
  have number : x.toBitVec = BitVec.ofNat 64 x.toNat := BitVec.eq_of_toNat_eq (by simp)
  rw [choice, number] at env ⊢
  obtain ⟨goal, chosen⟩ : ∃ goal, goal = min x.toNat 208333 := ⟨_, rfl⟩
  rw [← chosen] at env ⊢
  have low2 := total.owned owns.stack
  refine leads_pause (known := fun out =>
    Changes [(r 4 - 264#64, 8), (r 4 - 280#64, 8)] m2 out ∧
    readLE out (r 4 - 264#64) 8 = BitVec.ofNat 64 x.toNat ∧
    readLE out (r 4 - 280#64) 8 = BitVec.ofNat 64 goal ∧ ParseHost p lib H fs kind v out)
    ⟨by region, by x_fact, by x_fact, env⟩ fun m3 ⟨stores, number, goalSlot, env⟩ => ?_
  have stored2 : Changes [(r 4 - 4824#64, 4832)] m2 m3 :=
    changes_parts stores (by simpa using ⟨by region, by region⟩)
  have later := Since.changes (H := H) stored2 (by simpa using low2)
  have total3 := total.trans later (by simp) (by simpa using .inl (.inr (.inr .refl)))
  have middle : Copy m m2 (r 4 - 312#64) (r 4 - 312#64) 320 := by
    have first := changes_copy changes (a := r 4 - 312#64) (n := 320) (by simpa using by region)
    have second := step.copy (taken_part low' (b := r 4 - 312#64) (k := 320) (by region))
      (by simpa using ⟨by region, by region⟩)
    exact copy_trans second first
  have object : Copy m m3 h h 24 := by
    have first := now.copy owns.object (by simpa using three)
    have second := step.copy (now.owned owns.object) (by simpa using ⟨by region, by region⟩)
    exact copy_trans (changes_copy stores (by simpa using ⟨by region, by region⟩))
      (copy_trans second first)
  have upper : Copy m m3 (r 4 - 256#64) (r 4 - 256#64) 264 := by
    have part := copy_slice middle 56 264 (by omega)
    rw [show r 4 - 312#64 + BitVec.ofNat 64 56 = r 4 - 256#64 by bv_omega] at part
    exact copy_trans (changes_copy stores (by simpa using ⟨by region, by region⟩)) part
  have frame3 : ReaderFrame r v l m3 := frame.copied (by
    have part := copy_slice upper 192 72 (by omega)
    rwa [show r 4 - 256#64 + BitVec.ofNat 64 192 = r 4 - 64#64 by bv_omega] at part)
  have pair2 := pair'.since step (by simpa using ⟨by region, by region⟩)
  have pair3 := pair2.since later (by simpa using by region)
  have feed3 := feed2.since later (by simpa using by region) (by simpa using by region)
  have started : RowsLoop p lib H fs kind v l itemLayout r m a b h size 4760 4824 4832 1 x.toNat
      tail 0#64 0 0 [] x.toNat tail m3 := by
    refine ⟨env, frame3, feed3, pair3, total3, .empty, by x_fact, ?_, ?_, .nil, .start⟩
    · change readLE m3 (h + 8#64) 8 = 0#64
      x_fact
    · change readLE m3 (h + 16#64) 8 = 0#64
      x_fact
  have argument3 : readLE m3 (r 4 - 304#64) 8 = r 7 := by
    have part := copy_slice middle 8 8 (by omega)
    rw [show r 4 - 312#64 + BitVec.ofNat 64 8 = r 4 - 304#64 by bv_omega] at part
    x_fact
  have input3 : readLE m3 (r 4 - 288#64) 8 = h - 80#64 := by
    have part := copy_slice middle 24 8 (by omega)
    rw [show r 4 - 312#64 + BitVec.ofNat 64 24 = r 4 - 288#64 by bv_omega] at part
    x_fact
  have same : Copy m m3 (r 4 - 256#64) (r 4 - 256#64) 192 := fun i lt => upper i (by omega)
  have slots : ItemSlots r h (readLE m3 (r 4 - 296#64) 8) goal x.toNat m3 :=
    ⟨argument3, rfl, input3, goalSlot, number⟩
  refine leads_branch (fun none => ?_) fun some => ?_
  · have zero : x.toNat = 0 := ofNat_zero (by omega) none
    refine .done (itemsDone found _ (.inl ⟨0#64, 0, [], tail, ?_, same, argument3, by omega,
      rfl, rfl,
      by x_fact, by x_fact⟩))
    simpa only [zero, List.length_nil] using started
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
  exact (itemBatches (xs := []) site owns room (by omega) (by omega) limit started slots same
    (by simp) (goal := goal) (by simp; omega) (by omega) (by simp; omega) (by x_fact)
    (by x_fact)).bind fun t done => .done (itemsDone found t done)

end BtcLean.Impl.ISA.X86.Parse
