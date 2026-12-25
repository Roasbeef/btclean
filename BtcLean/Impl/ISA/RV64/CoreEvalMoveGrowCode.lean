import BtcLean.Impl.ISA.Core.RelocatedMany
import BtcLean.Impl.ISA.Core.Space
import BtcLean.Impl.ISA.RV64.CoreEvalGrowFill
import BtcLean.Impl.ISA.RV64.CoreEvalMoveCode
import BtcLean.Impl.ISA.RV64.CoreEvalMultiCounts

/-!
  # Moving a byte vector onto a full script stack on RV64

  Without room for one more header the function requests a block of twice
  the size. It writes the new header behind the place of the old ones, moves
  the old headers one by one and releases the old block.

  Checked claims:
  * The request has room for twice the old number of headers, and for one
    header if there was no block.
  * The loop moves every old header and changes nothing else.
  * The release names the old block and its exact size.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core (Relocated)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec out src array a b c cell : Word}
  {r g : Nat → Word} {n i : Nat}

/-- Checked instructions preserve the code. -/
theorem MoveLinked.trace {s t : State} (h : MoveLinked p s.mem) (path : CheckedTrace p s t) :
    MoveLinked p t.mem :=
  ⟨path.mapped h.1 h.2.2, h.2⟩

/-- The slot in which the function keeps the address of its argument. -/
def moverSpill : List (Word × Nat) := [(18446744073709551512#64, 8)]

/-- The larger block is requested. -/
theorem moverRequest (linked : MoveLinked p m) (room' : Room p 65776 1744 0 sp)
    (live : Regs (moverLive g sp vec cell) r) (at_ : r 8 = out + word (24 * n))
    (vecAt : r 10 = vec) (from_ : r 11 = src) (full : r 16 = out + word (24 * n))
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0) (first : readLE m vec 8 = out)
    (small : n ≤ 1100)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (limit : readLE m mostAt 8 = most) (limitRead : DataAccess p.readable mostAt 8) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 112, r, m⟩ (fun t => ∃ q,
      Calling (sp + 18446744073709551504#64) q t.mem (HeapService.new).base
        (coreRV64StackMoveBase + 314) t ∧ t.regs 10 = word (24 * grown n) ∧
      Regs (moverLive g sp vec cell) q ∧ q 8 = out + word (24 * n) ∧ q 21 = out ∧
      q 23 = word (24 * grown n) ∧ q 24 = word (24 * n) ∧
      readLE t.mem (sp + 18446744073709551512#64) 8 = src ∧
      Changes (spots sp moverSpill) m t.mem) := by
  obtain ⟨linked, ex⟩ := linked
  have a0 := first_access read even 8 (by decide) (by decide)
  have at1 : coreRV64StackMoveBase + 2804090#64 = thirdAt := by decide
  have at2 : coreRV64StackMoveBase + 2816010#64 = mostAt := by decide
  have huge : (word n == most) = false := by
    have := X86.Counts.same (n := n) (k := 384307168202282325) (by omega) (by decide)
    rw [show word 384307168202282325 = most from rfl] at this
    rw [this]
    simp
    omega
  have old := X86.Counts.value (n := n) (by omega)
  have limits : ∀ k ≤ 2304, 0 < k → decide ((word k).toNat ≤ most.toNat) = true ∧
      (word k == 0#64) = false := by
    intro k le pos
    have v := X86.Counts.value (n := k) (by omega)
    constructor
    · rw [v]
      exact decide_eq_true (le.trans (by decide))
    · have := X86.Counts.same (n := k) (k := 0) (by omega) (by decide)
      rw [show word 0 = 0#64 from rfl] at this
      rw [this]
      simp
      omega
  obtain ⟨r2, r3, r4, r9, r18, r19, r25, r26, r27⟩ := mover_all live
  by_cases none : n = 0
  · subst none
    have both := limits 1 (by decide) (by decide)
    have size := tripled 1
    have zero : out + word (24 * 0) = out := BitVec.add_zero out
    have null : (0#64 : Word).sshiftRight 3 * third = word 0 := by decide
    rv_steps 8 linked ex room' [r2, at_, vecAt, from_, full, first, at1, at2, ratio, limit, huge,
      BitVec.add_right_neg, null, zero, beq_self_eq_true, both.1, both.2, bne,
      show (1#64 + word 0 : Word) = word 1 by decide,
      show decide ((word 1).toNat < (word 0).toNat) = false by decide]
    refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      size, ?_, ?_, rfl, size, rfl, X86.StackReads.eight _ _ _, by rv_spots⟩
    · simp [Regs, moverLive, put_apply, *]
    · simpa [put_apply] using at_
  · have size : grown n = 2 * n := by unfold grown; omega
    have twice : word n + word n = word (2 * n) := by rw [X86.Counts.add, two_mul]
    have both := limits (2 * n) (by omega) (by omega)
    have carry : decide ((word (2 * n)).toNat < (word n).toNat) = false := by
      rw [old, X86.Counts.value (by omega)]
      exact decide_eq_false (by omega)
    have ends := X86.Counts.differ out (n := 24 * n) (by omega) (by omega)
    rv_steps 8 linked ex room' [r2, at_, vecAt, from_, full, first, at1, at2, ratio, limit, huge,
      Multi.quotient (show n ≤ 100000 by omega), ends, twice, carry, both.1, both.2, bne,
      tripled (2 * n), X86.Counts.distance]
    refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      congrArg (fun k => word (24 * k)) size.symm, ?_, at_, rfl,
      congrArg (fun k => word (24 * k)) size.symm, rfl, X86.StackReads.eight _ _ _, by rv_spots⟩
    simp [Regs, moverLive, put_apply, *]

/-- The registers while the headers move. -/
def relocateLive (g : Nat → Word) (sp vec cell out array : Word) (n : Nat) :
    List (Nat × Word) :=
  [(2, sp + 18446744073709551504#64), (3, g 3), (4, g 4), (9, g 9), (18, vec), (19, cell),
    (25, g 25), (26, g 26), (27, g 27), (8, out + word (24 * n)), (16, out + word (24 * n)),
    (21, out), (22, array), (23, array + word (24 * grown n))]

/-- These registers one by one. -/
theorem relocate_all (h : Regs (relocateLive g sp vec cell out array n) r) :
    r 2 = sp + 18446744073709551504#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 9 = g 9 ∧ r 18 = vec ∧
    r 19 = cell ∧ r 25 = g 25 ∧ r 26 = g 26 ∧ r 27 = g 27 ∧ r 8 = out + word (24 * n) ∧
    r 16 = out + word (24 * n) ∧ r 21 = out ∧ r 22 = array ∧
    r 23 = array + word (24 * grown n) := by
  simpa [Regs, relocateLive] using h

/-- The epilogue needs a part of them. -/
theorem relocate_live (h : Regs (relocateLive g sp vec cell out array n) r) :
    Regs (moverLive g sp vec cell) r := fun v mem => h v (by
  simp only [moverLive, relocateLive, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
  tauto)

/-- Tests of the two ends of the old block. -/
private theorem old_ends (small : n ≤ 1100) :
    (out + word (24 * n) == out) = decide (n = 0) := by
  by_cases none : n = 0
  · simp [none, word]
  · rw [X86.Counts.differ out (n := 24 * n) (by omega) (by omega)]
    simp [none]

/-- The new header is written, the source is cleared, and the loop starts if
there is an old header. -/
theorem moverStart (linked : MoveLinked p m) (room' : Room p 65776 1744 0 sp)
    (live : Regs (moverLive g sp vec cell) r) (at_ : r 8 = out + word (24 * n))
    (outAt : r 21 = out) (size : r 23 = word (24 * grown n)) (old : r 24 = word (24 * n))
    (block : r 10 = array) (spilled : readLE m (sp + 18446744073709551512#64) 8 = src)
    (read : Span p.readable vec 24) (evenV : vec.toNat % 8 = 0)
    (cap : readLE m (vec + 16#64) 8 = out + word (24 * n))
    (write : Span p.writable (array + word (24 * n)) 24) (evenA : array.toNat % 8 = 0)
    (source : Span p.readable src 24) (clear : Span p.writable src 24) (evenS : src.toNat % 8 = 0)
    (apart : Apart (array + word (24 * n), 24) (src, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = b) (stop : readLE m (src + 16#64) 8 = c) (small : n ≤ 1100)
    (null : n = 0 ↔ out = 0) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 314, r, m⟩ (fun t =>
      t.pc = coreRV64StackMoveBase + (if n = 0 then 282 else 206) ∧
      Regs (relocateLive g sp vec cell out array n) t.regs ∧
      (n = 0 → t.regs 20 = array + word 24) ∧ (n ≠ 0 → t.regs 15 = out ∧ t.regs 14 = array) ∧
      Changes [(array + word (24 * n), 24), (src, 24)] m t.mem ∧
      readLE t.mem (array + word (24 * n)) 8 = a ∧
      readLE t.mem (array + word (24 * n) + 8#64) 8 = b ∧
      readLE t.mem (array + word (24 * n) + 16#64) 8 = c ∧ readLE t.mem src 8 = 0) := by
  obtain ⟨linked, ex⟩ := linked
  have ends := old_ends (out := out) small
  obtain ⟨place, at'⟩ : ∃ x, x = array + word (24 * n) := ⟨_, rfl⟩
  have evenP : place.toNat % 8 = 0 := at' ▸ header_even evenA n
  rw [← at'] at write apart ⊢
  have flip (o : Word) : array + (word (24 * n) + o) = place + o := by rw [at', BitVec.add_assoc]
  have v16 := field_access read evenV 16#64 8 (by decide) (by decide)
  have w8 := field_access write evenP 8#64 8 (by decide) (by decide)
  have w16 := field_access write evenP 16#64 8 (by decide) (by decide)
  have w0 := first_access write evenP 8 (by decide) (by decide)
  have s8 := field_access source evenS 8#64 8 (by decide) (by decide)
  have s16 := field_access source evenS 16#64 8 (by decide) (by decide)
  have s0 := first_access source evenS 8 (by decide) (by decide)
  have c8 := field_access clear evenS 8#64 8 (by decide) (by decide)
  have c16 := field_access clear evenS 16#64 8 (by decide) (by decide)
  have c0 := first_access clear evenS 8 (by decide) (by decide)
  have fromS := header_past apart.symm
  have ended : word (24 * grown n) + array = array + word (24 * grown n) := BitVec.add_comm _ _
  have one : (place, 24) ∈ [(place, 24), (src, 24)] := by simp
  have two : (src, 24) ∈ [(place, 24), (src, 24)] := by simp
  have built (h : Memory) (x y z : Word) (same : h = storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 (storeLE 8 (storeLE 8 m (place + 8#64) x) place y) (place + 16#64) z)
      (src + 16#64) 0) (src + 8#64) 0) src 0) : Changes [(place, 24), (src, 24)] m h := by
    rw [same]
    exact changes_first (changes_field (changes_field (changes_field (changes_first (changes_field
      .refl one 8#64 (by decide)) one (by decide)) one 16#64 (by decide)) two 16#64 (by decide))
      two 8#64 (by decide)) two (by decide)
  obtain ⟨r2, r3, r4, r9, r18, r19, r25, r26, r27⟩ := mover_all live
  by_cases none : n = 0
  · have empty : (out == 0#64) = true := by simpa using null.mp none
    rw [decide_eq_true none] at ends
    rv_steps 9 linked ex room' [r2, r18, at_, outAt, size, old, block, spilled, cap, first,
      last, stop, flip, ← at', ends, empty] 282
    refine ⟨_, .refl, by simp [none], ?_, fun _ => rfl, fun some => absurd none some,
      built _ _ _ _ rfl, ?_, ?_, ?_, X86.StackReads.eight _ _ _⟩
    · simp [Regs, relocateLive, put_apply, r2, r3, r4, r9, r18, r19, r25, r26, r27, at_, outAt,
        ended]
    all_goals simp (disch := decide) only [fromS, X86.StackReads.skip, X86.StackReads.skipTop,
      X86.StackReads.topSkips, X86.StackReads.eight]
  · rw [decide_eq_false none] at ends
    rv_steps 9 linked ex room' [r2, r18, at_, outAt, size, old, block, spilled, cap, first,
      last, stop, flip, ← at', ends] 206
    refine ⟨_, .refl, by simp [none], ?_, fun no => absurd no none, fun _ => ⟨rfl, rfl⟩,
      built _ _ _ _ rfl, ?_, ?_, ?_, X86.StackReads.eight _ _ _⟩
    · simp [Regs, relocateLive, put_apply, *]
    all_goals simp (disch := decide) only [fromS, X86.StackReads.skip, X86.StackReads.skipTop,
      X86.StackReads.topSkips, X86.StackReads.eight]

/-- One step of the loop. -/
private theorem relocateOne {s d : Word} (linked : MoveLinked p m)
    (held : Regs (relocateLive g sp vec cell out array n) r) (from_ : r 15 = s) (to_ : r 14 = d)
    (space : Span p.writable d 24) (read : Span p.readable s 24) (evenD : d.toNat % 8 = 0)
    (evenS : s.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 206, r, m⟩ (fun t =>
      t.pc = coreRV64StackMoveBase + (if s + 24 = out + word (24 * n) then 226 else 206) ∧
      Regs (relocateLive g sp vec cell out array n) t.regs ∧ t.regs 15 = s + 24 ∧
      t.regs 14 = d + 24 ∧ Scan.Framed m t.mem d 24 ∧
      ∀ a b c, Core.Output.Header m s a b c → Core.Output.Header t.mem d a b c) := by
  obtain ⟨linked, ex⟩ := linked
  have s8 := field_access read evenS 8#64 8 (by decide) (by decide)
  have s16 := field_access read evenS 16#64 8 (by decide) (by decide)
  have s0 := first_access read evenS 8 (by decide) (by decide)
  have w8 := field_access space evenD 8#64 8 (by decide) (by decide)
  have w16 := field_access space evenD 16#64 8 (by decide) (by decide)
  have w0 := first_access space evenD 8 (by decide) (by decide)
  have all := relocate_all held
  have same : (out + word (24 * n) == s + 24#64) = decide (s + 24 = out + word (24 * n)) := by
    rw [Bool.beq_comm]
    rfl
  rv_steps 4 linked ex linked [from_, to_, all.2.2.2.2.2.2.2.2.2.1, bne] 226 206
  have keep : Scan.Framed m (storeLE 8 (storeLE 8 (storeLE 8 m (d + 8#64) (readLE m (s + 8#64) 8))
      (d + 16#64) (readLE m (s + 16#64) 8)) d (readLE m s 8)) d 24 := by
    have first (h : Memory) (v : Word) : storeLE 8 h d v = storeLE 8 h (d + 0) v := by simp
    rw [first]
    iterate 3 apply Scan.Framed.write (by decide)
    exact fun _ _ _ => rfl
  refine ⟨_, .refl, ?_, ?_, rfl, rfl, keep, ?_⟩
  · simp only [same]
    by_cases last : s + 24#64 = out + word (24 * n) <;> simp [last]
  · simp [Regs, relocateLive, put_apply, all]
  · rintro x y z ⟨h0, h8, h16⟩
    refine ⟨(X86.StackReads.eight _ _ _).trans h0, Eq.trans ?_ h8, Eq.trans ?_ h16⟩
    · change readLE _ (d + 8#64) 8 = readLE m (s + 8#64) 8
      simp (disch := decide) only [X86.StackReads.skip, X86.StackReads.skipTop,
        X86.StackReads.eight]
    · change readLE _ (d + 16#64) 8 = readLE m (s + 16#64) 8
      simp (disch := decide) only [X86.StackReads.skipTop, X86.StackReads.eight]

/-- The loop moves all old headers. -/
private theorem relocateLoop {regs : Nat → Word} {heap : Memory} {i : Nat}
    (linked : MoveLinked p heap) (read : Span p.readable out (24 * n)) (evenO : out.toNat % 8 = 0)
    (write : Span p.writable array (24 * n)) (evenA : array.toNat % 8 = 0)
    (apart : DisjointRead array (24 * n) out (24 * n)) (bound : n ≤ 1100) (more : i < n)
    (prev : Relocated m heap out array i)
    (held : Regs (relocateLive g sp vec cell out array n) regs)
    (from_ : regs 15 = out + word (24 * i)) (to_ : regs 14 = array + word (24 * i)) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 206, regs, heap⟩ (fun t =>
      t.pc = coreRV64StackMoveBase + 226 ∧
      Regs (relocateLive g sp vec cell out array n) t.regs ∧ Relocated m t.mem out array n) := by
  obtain ⟨⟨pc, regs', heap'⟩, path, pcE, held', from', to', keep, header⟩ :=
    relocateOne linked held from_ to_ (write.field (24 * i) 24 (by omega))
      (read.field (24 * i) 24 (by omega)) (header_even evenA i) (header_even evenO i)
  dsimp only at pcE held' from' to' keep header
  rw [Relocated.advanceSlot] at pcE from' to'
  have moved : Relocated m heap' out array (i + 1) :=
    prev.advanceMany apart more (by omega) keep header
  by_cases last : i + 1 = n
  · rw [ite_eq_left (by rw [last])] at pcE
    exact ⟨_, path, pcE, held', last ▸ moved⟩
  · rw [ite_eq_right (mt (Relocated.sameSlotMany out (by omega) (by omega)).mp last)] at pcE
    subst pcE
    obtain ⟨w, rest, result⟩ := relocateLoop (linked.trace path) read evenO write evenA apart bound
      (by omega : i + 1 < n) moved held' from' to'
    exact ⟨w, path.trans rest, result⟩
termination_by n - i

private theorem lastIndex : ∀ k < 1100,
    ((word (24 * k) >>> 3 * spanThird) <<< 3) >>> 3 + 2#64 = word (k + 2) := by
  decide +kernel

/-- The number of headers with the new one, computed from the last old one. -/
private theorem behindLast (some : 0 < n) (small : n ≤ 1100) :
    (((out + (word (24 * n) + (18446744073709551592#64 + -out))) >>> 3 * spanThird) <<< 3) >>> 3 +
      2#64 = word (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have back : out + (word (24 * (k + 1)) + (18446744073709551592#64 + -out)) = word (24 * k) := by
    rw [← BitVec.add_assoc (word _), BitVec.add_comm (word _ + _), ← BitVec.add_assoc,
      BitVec.add_right_neg, BitVec.zero_add, Nat.mul_succ, ← X86.Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [back]
  exact lastIndex k (by omega)

/-- The old block is released. -/
private theorem moverRelease (linked : MoveLinked p m)
    (held : Regs (relocateLive g sp vec cell out array n) r) (some : 0 < n) (small : n ≤ 1100)
    (nonnull : out ≠ 0) (span : readLE m spanAt 8 = spanThird)
    (spanRead : DataAccess p.readable spanAt 8) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 226, r, m⟩ (fun t => ∃ q,
      Calling (sp + 18446744073709551504#64) q m (HeapService.delete).base
        (coreRV64StackMoveBase + 282) t ∧ t.regs 10 = out ∧ t.regs 11 = word (24 * n) ∧
      Regs (relocateLive g sp vec cell out array n) q ∧
      q 20 = array + word (24 * (n + 1))) := by
  obtain ⟨linked, ex⟩ := linked
  have null : (out == 0#64) = false := by simpa using nonnull
  have at1 : coreRV64StackMoveBase + 2804098#64 = spanAt := by decide
  have all := relocate_all held
  obtain ⟨r2, r3, r4, r9, r18, r19, r25, r26, r27, r8, r16, r21, r22, r23⟩ := all
  rv_steps 2 linked ex spanRead [r8, r16, r21, r22, at1, span, null, beq_self_eq_true,
    X86.Counts.distance, behindLast some small, tripled (n + 1)]
  refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    rfl, rfl, ?_, ?_⟩
  · simp [Regs, relocateLive, put_apply, *]
  · exact BitVec.add_comm _ _

/-- The three pointers of the stack are replaced. -/
theorem moverInstall (linked : MoveLinked p m) (r18 : r 18 = vec) (r22 : r 22 = array)
    (r23 : r 23 = array + word (24 * grown n)) (last : r 20 = array + word (24 * (n + 1)))
    (write : Span p.writable vec 24) (even : vec.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 282, r, m⟩ (fun t =>
      t.pc = coreRV64StackMoveBase + 76 ∧ t.regs = r ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  obtain ⟨linked, ex⟩ := linked
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  rv_steps 4 linked ex linked [r18, r22, r23, last] 76
  refine ⟨_, .refl, rfl, rfl, by rv_fields, ?_, ?_, X86.StackReads.eight _ _ _⟩
  all_goals rv_norm [r22]

/-- From the new block to the release of the old one, or to the end if there
was none. -/
theorem moverHeaders (linked : MoveLinked p m) (room' : Room p 65776 1744 0 sp)
    (live : Regs (moverLive g sp vec cell) r) (at_ : r 8 = out + word (24 * n))
    (outAt : r 21 = out) (size : r 23 = word (24 * grown n)) (old : r 24 = word (24 * n))
    (block : r 10 = array) (spilled : readLE m (sp + 18446744073709551512#64) 8 = src)
    (vecRead : Span p.readable vec 24) (evenV : vec.toNat % 8 = 0)
    (cap : readLE m (vec + 16#64) 8 = out + word (24 * n))
    (write : Span p.writable (array + word (24 * n)) 24) (evenA : array.toNat % 8 = 0)
    (source : Span p.readable src 24) (clear : Span p.writable src 24) (evenS : src.toNat % 8 = 0)
    (apartS : Apart (array + word (24 * n), 24) (src, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = b) (stop : readLE m (src + 16#64) 8 = c) (small : n ≤ 1100)
    (fill : Span p.writable array (24 * n)) (read : Span p.readable out (24 * n))
    (evenO : out.toNat % 8 = 0) (apart : DisjointRead array (24 * n) out (24 * n))
    (null : n = 0 ↔ out = 0) (spanRead : DataAccess p.readable spanAt 8)
    (span : ∀ heap, Changes [(array, 24 * grown n), (src, 24)] m heap →
      readLE heap spanAt 8 = spanThird) :
    CheckedArrives p ⟨coreRV64StackMoveBase + 314, r, m⟩ (fun t => ∃ one two,
      Changes [(array + word (24 * n), 24), (src, 24)] m one ∧
      readLE one (array + word (24 * n)) 8 = a ∧
      readLE one (array + word (24 * n) + 8#64) 8 = b ∧
      readLE one (array + word (24 * n) + 16#64) 8 = c ∧ readLE one src 8 = 0 ∧
      Relocated one two out array n ∧
      if n = 0 then t.pc = coreRV64StackMoveBase + 282 ∧ t.mem = two ∧
        Regs (relocateLive g sp vec cell out array n) t.regs ∧
        t.regs 20 = array + word (24 * (n + 1))
      else ∃ q, Calling (sp + 18446744073709551504#64) q two (HeapService.delete).base
          (coreRV64StackMoveBase + 282) t ∧ t.regs 10 = out ∧ t.regs 11 = word (24 * n) ∧
        Regs (relocateLive g sp vec cell out array n) q ∧ q 20 = array + word (24 * (n + 1))) := by
  obtain ⟨⟨pc1, r1, one⟩, path1, pcE, held, none', some', keep, h0, h8, h16, zero⟩ :=
    moverStart linked room' live at_ outAt size old block spilled vecRead evenV cap write evenA
      source clear evenS apartS first last stop small null
  dsimp only at *
  by_cases none : n = 0
  · rw [ite_eq_left none] at pcE
    refine ⟨_, path1, one, one, keep, h0, h8, h16, zero, ?_, ?_⟩
    · subst none
      exact ⟨fun _ _ _ => rfl, by simp⟩
    · rw [ite_eq_left none]
      exact ⟨pcE, rfl, held, (none' none).trans (by rw [none])⟩
  rw [ite_eq_right none] at pcE
  subst pcE
  have zeroAdd (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
  obtain ⟨⟨pc2, r2, two⟩, path2, pcE, held, moved⟩ := relocateLoop (m := one) (i := 0)
    (linked.trace path1) read evenO fill evenA apart small (by omega)
    ⟨fun _ _ _ => rfl, by simp⟩ held ((some' none).1.trans (zeroAdd _).symm)
    ((some' none).2.trans (zeroAdd _).symm)
  dsimp only at *
  subst pcE
  have whole : Changes [(array, 24 * grown n), (src, 24)] m two := by
    have size' : 24 * n ≤ 24 * grown n := by unfold grown; omega
    refine (keep.parts (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_cons_self, place_inside n (small.trans (by decide))⟩,
      List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩⟩)).trans ?_
    exact (Changes.framed moved.1 (List.mem_singleton_self _)).parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, Part.head size'⟩)
  obtain ⟨t, path3, q, call, arg, count, rest⟩ := moverRelease
    ((linked.trace path1).trace path2) held (by omega) small (fun eq => none (null.mpr eq))
    (span two whole) spanRead
  exact ⟨t, path1.trans (path2.trans path3), one, two, keep, h0, h8, h16, zero, moved, by
    rw [ite_eq_right none]; exact ⟨q, call, arg, count, rest⟩⟩

end BtcLean.Impl.ISA.RV64.CoreEval
