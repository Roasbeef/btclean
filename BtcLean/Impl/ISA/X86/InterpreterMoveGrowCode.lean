import BtcLean.Impl.ISA.Core.RelocatedMany
import BtcLean.Impl.ISA.Core.Space
import BtcLean.Impl.ISA.RV64.EvalLimit
import BtcLean.Impl.ISA.X86.CountTests
import BtcLean.Impl.ISA.X86.InterpreterGrowEnter
import BtcLean.Impl.ISA.X86.InterpreterMoveCode

/-!
  # Moving a byte vector onto a full script stack on x86-64

  Without room for one more header the function requests a block of twice
  the size. It writes the new header behind the place of the old ones, moves
  the old headers one by one and releases the old block.

  Checked claims:
  * The request has room for twice the old number of headers, and for one
    header if there was no block.
  * The loop moves every old header and changes nothing else.
  * The release names the old block and its exact size.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core (Relocated grown)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out src array a b c : Word}
  {r g : Nat → Word} {f : Flags} {n i : Nat}

/-- Checked instructions preserve the code. -/
theorem MoveLinked.trace {s t : State} (h : MoveLinked p s.mem) (path : CheckedTrace p s t) :
    MoveLinked p t.mem :=
  ⟨fun i lt => (path.frame (p.protectedCode _ (h.2.2 i lt).2)).trans (h.1 i lt), h.2⟩

/-- The larger block is requested. -/
theorem moveRequest (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (at_ : r 3 = out + word (24 * n))
    (from_ : r 5 = src) (vecAt : r 7 = vec) (vecAt' : r 12 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out) (small : n ≤ 4000256) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 128, r, f, m, fs⟩ (fun t => ∃ heap q,
      Calling (sp + 18446744073709551520#64) fs q heap (HeapService.new).base
        (coreAMD64StackMoveBase + 400) t ∧ t.regs 7 = word (24 * grown n) ∧
      (q 3 = out + word (24 * n) ∧ q 5 = src ∧ q 12 = vec ∧ q 13 = out ∧
        q 15 = word (24 * grown n)) ∧
      readLE t.mem (sp + 18446744073709551528#64) 8 = word (24 * n) ∧
      Changes (spots sp [(18446744073709551528#64, 8), (18446744073709551512#64, 8)]) m t.mem) := by
  obtain ⟨linked, ex⟩ := linked
  have a0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have count : (out + (word (24 * n) + -out)).sshiftRight 3 * 12297829382473034411#64 = word n := by
    have := RV64.Eval.count out (n := n) (by omega)
    rwa [BitVec.sub_eq_add_neg, BitVec.add_assoc] at this
  have huge : (word n == 384307168202282325#64) = false := by
    have := Counts.same (n := n) (k := 384307168202282325) (by omega) (by decide)
    rw [show word 384307168202282325 = 384307168202282325#64 from rfl] at this
    rw [this]
    simp
    omega
  have ends : (out + word (24 * n) == out) = decide (n = 0) := by
    by_cases none : n = 0
    · simp [none, word]
    · rw [Counts.differ out (n := 24 * n) (by omega) (by omega)]
      simp [none]
  have old := Counts.value (n := n) (by omega)
  have one : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have fits : ∀ k ≤ 8000512, 0 < k → (decide ((word k).toNat < (384307168202282325#64).toNat) ||
      word k == 384307168202282325#64) = true ∧ (word k == 0#64) = false := by
    intro k le pos
    have v := Counts.value (n := k) (by omega)
    constructor
    · rw [v, decide_eq_true (by simp; omega), Bool.true_or]
    · have := Counts.same (n := k) (k := 0) (by omega) (by decide)
      rw [show word 0 = 0#64 from rfl] at this
      rw [this]
      simp
      omega
  x86_steps 1 linked ex room [top, at_, from_, vecAt, vecAt', first, count, huge, ends,
    Bool.false_eq_true, ↓reduceIte]
  by_cases none : n = 0
  · subst none
    rw [decide_eq_true rfl] at ends
    x86_steps 4 linked ex room [ends, top, at_, from_, vecAt, vecAt', Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff,
      Counts.span, Counts.distance, one, beq_self_eq_true,
      (fits 1 (by decide) (by decide)).1, show word 1 = 1#64 from rfl,
      show decide ((1#64 : Word).toNat < (word 0).toNat) = false by decide,
      show (1#64 == 0#64) = false from rfl]
    refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      fun _ _ => rfl⟩, ?_, ?_, ?_, by spot_changes⟩
    · exact (by decide : (1#64 + 1#64 <<< 1) <<< 3 = word (24 * grown 0))
    · refine ⟨at_, from_, vecAt', rfl, ?_⟩
      exact (by decide : (1#64 + 1#64 <<< 1) <<< 3 = word (24 * grown 0))
    · x86_norm [word]
  · rw [decide_eq_false none] at ends
    have size : grown n = 2 * n := by unfold grown; omega
    have twice : word n + word n = word (2 * n) := by rw [Counts.add, two_mul]
    have both := fits (2 * n) (by omega) (by omega)
    have carry : decide ((word (2 * n)).toNat < (word n).toNat) = false := by
      rw [old, Counts.value (by omega)]
      simp
      omega
    x86_steps 4 linked ex room [ends, top, at_, from_, vecAt, vecAt', Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff,
      Counts.span, Counts.distance, one, beq_self_eq_true, twice,
      carry, both.1, both.2]
    have bytes : (word (2 * n) + word (2 * n) <<< 1) <<< 3 = word (24 * grown n) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, size]
      omega
    refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      fun _ _ => rfl⟩, bytes, ⟨at_, from_, vecAt', rfl, bytes⟩, ?_, by spot_changes⟩
    x86_norm [word]

/-- The registers while the headers move. -/
def Rehousing (sp vec out src array : Word) (n : Nat) (regs : Nat → Word) : Prop :=
  regs 4 = sp + 18446744073709551520#64 ∧ regs 3 = out + word (24 * n) ∧ regs 5 = src ∧
    regs 6 = out + word (24 * n) ∧ regs 12 = vec ∧ regs 13 = out ∧ regs 14 = array ∧
    regs 15 = array + word (24 * grown n)

/-- The new header is written, the source is cleared, and the loop starts if
there is an old header. -/
theorem moveStart (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (at_ : r 3 = out + word (24 * n))
    (from_ : r 5 = src) (vecAt : r 12 = vec) (outAt : r 13 = out)
    (size : r 15 = word (24 * grown n)) (block : r 0 = array)
    (spilled : readLE m (sp + 18446744073709551528#64) 8 = word (24 * n))
    (read : UserSpan p.readable vec 24) (cap : readLE m (vec + 16#64) 8 = out + word (24 * n))
    (write : UserSpan p.writable (array + word (24 * n)) 24)
    (source : UserSpan p.readable src 24) (clear : UserSpan p.writable src 24)
    (apart : Apart (array + word (24 * n), 24) (src, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = b) (stop : readLE m (src + 16#64) 8 = c)
    (small : n ≤ 4000256) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 400, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + (if n = 0 then 317 else 272) ∧ t.fsBase = fs ∧
      Rehousing sp vec out src array n t.regs ∧
      (n = 0 → t.regs 0 = array + word 24) ∧ (n ≠ 0 → t.regs 0 = out ∧ t.regs 2 = array) ∧
      Changes [(array + word (24 * n), 24), (src, 24)] m t.mem ∧
      readLE t.mem (array + word (24 * n)) 8 = a ∧
      readLE t.mem (array + word (24 * n) + 8#64) 8 = b ∧
      readLE t.mem (array + word (24 * n) + 16#64) 8 = c ∧ readLE t.mem src 8 = 0) := by
  obtain ⟨linked, ex⟩ := linked
  have v16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  obtain ⟨place, at'⟩ : ∃ x, x = array + word (24 * n) := ⟨_, rfl⟩
  rw [← at'] at write apart ⊢
  have flip : word (24 * n) + array = place := by rw [at', BitVec.add_comm]
  have flip16 : word (24 * n) + (array + 16#64) = place + 16#64 := by
    rw [← BitVec.add_assoc, flip]
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  have s16 : UserSpan p.readable (src + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable src 16 := by simpa using source.field 0 16 (by decide)
  have c16 : UserSpan p.writable (src + 16#64) 8 := clear.field 16 8 (by decide)
  have c0 : UserSpan p.writable src 16 := by simpa using clear.field 0 16 (by decide)
  have ends : (out + word (24 * n) == out) = decide (n = 0) := by
    by_cases none : n = 0
    · simp [none, word]
    · rw [Counts.differ out (n := 24 * n) (by omega) (by omega)]
      simp [none]
  x86_steps 5 linked ex room [ends, top, at_, from_, vecAt, outAt, size, block, spilled, cap, first,
    last, stop, flip, flip16] 317 272
  have fromS := header_past apart.symm
  have ended : word (24 * grown n) + array = array + word (24 * grown n) := BitVec.add_comm _ _
  have one : (place, 24) ∈ [(place, 24), (src, 24)] := by simp
  have two : (src, 24) ∈ [(place, 24), (src, 24)] := by simp
  have built (h : Memory) (x y z w v u : Word) (same : h = storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 (storeLE 8 (storeLE 8 m (src + 16#64) x) (place + 16#64) y) place z)
      (place + 8#64) w) src v) (src + 8#64) u) : Changes [(place, 24), (src, 24)] m h := by
    rw [same]
    exact changes_field (changes_first (changes_field (changes_first (changes_field (changes_field
      .refl two 16#64 (by decide)) one 16#64 (by decide)) one (by decide)) one 8#64 (by decide))
      two (by decide)) two 8#64 (by decide)
  by_cases none : n = 0
  · rw [decide_eq_true none] at ends
    x86_steps 1 linked ex room [ends, at_, outAt, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] 317 272
    refine ⟨by dsimp only; decide, _, .refl, by simp [none], rfl, ?_, fun _ => rfl,
      fun some => absurd none some, built _ _ _ _ _ _ _ rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨top, at_, from_, rfl, vecAt, outAt, rfl, ended⟩
    all_goals simp (disch := decide) only [fromS, StackReads.skip, StackReads.topSkips,
      StackReads.skipTop, StackReads.eight]
  · rw [decide_eq_false none] at ends
    x86_steps 2 linked ex room [ends, at_, outAt, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] 317 272
    refine ⟨by dsimp only; decide, _, .refl, by simp [none], rfl, ?_, fun no => absurd no none,
      fun _ => ⟨rfl, rfl⟩, built _ _ _ _ _ _ _ rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨top, at_, from_, rfl, vecAt, outAt, rfl, ended⟩
    all_goals simp (disch := decide) only [fromS, StackReads.skip, StackReads.topSkips,
      StackReads.skipTop, StackReads.eight]

/-- One step of the loop. -/
private theorem moveOne {s d : Word} (linked : MoveLinked p m)
    (held : Rehousing sp vec out src array n r) (from_ : r 0 = s) (to_ : r 2 = d)
    (space : UserSpan p.writable d 24) (read : UserSpan p.readable s 24) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 272, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + (if s + 24 = out + word (24 * n) then 301 else 272) ∧
      t.fsBase = fs ∧ Rehousing sp vec out src array n t.regs ∧ t.regs 0 = s + 24 ∧
      t.regs 2 = d + 24 ∧ Scan.Framed m t.mem d 24 ∧
      ∀ a b c, Core.Output.Header m s a b c → Core.Output.Header t.mem d a b c) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r3, r5, r6, r12, r13, r14, r15⟩ := held
  have s16 : UserSpan p.readable (s + 16#64) 8 := read.field 16 8 (by decide)
  have s0 : UserSpan p.readable s 16 := by simpa using read.field 0 16 (by decide)
  have w16 : UserSpan p.writable (d + 16#64) 8 := space.field 16 8 (by decide)
  have w0 : UserSpan p.writable d 16 := by simpa using space.field 0 16 (by decide)
  x86_steps 3 linked ex w0 [from_, to_, r3] 301 272
  have same : (out + word (24 * n) == s + 24#64) = decide (s + 24 = out + word (24 * n)) := by
    rw [Bool.beq_comm]
    rfl
  have keep : Scan.Framed m (storeLE 8 (storeLE 8 (storeLE 8 m d (readLE m s 8)) (d + 8#64)
      (readLE m (s + 8#64) 8)) (d + 16#64) (readLE m (s + 16#64) 8)) d 24 := by
    refine Scan.Framed.write (by decide) (Scan.Framed.write (by decide) ?_)
    exact fun x j safe => (Core.Output.narrow safe (by decide : 8 ≤ 24)).read_store _ _
  refine ⟨?_, _, .refl, ?_, rfl, ⟨r4, r3, r5, r6, r12, r13, r14, r15⟩, rfl, rfl, keep, ?_⟩
  · dsimp only
    split <;> decide
  · simp only [same]
    by_cases last : s + 24#64 = out + word (24 * n) <;> simp [last]
  · rintro x y z ⟨h0, h8, h16⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← h0]
      simp (disch := decide) only [StackReads.topSkips, StackReads.eight]
    · rw [← h8]
      exact (StackReads.skip _ _ (by decide)).trans (StackReads.eight _ _ _)
    · rw [← h16]
      exact StackReads.eight _ _ _

/-- The loop moves all old headers. -/
private theorem moveLoop {regs : Nat → Word} {heap : Memory} {f : Flags} {i : Nat}
    (linked : MoveLinked p heap)
    (read : UserSpan p.readable out (24 * n)) (write : UserSpan p.writable array (24 * n))
    (apart : DisjointRead array (24 * n) out (24 * n)) (bound : n ≤ 4000256) (more : i < n)
    (prev : Relocated m heap out array i) (held : Rehousing sp vec out src array n regs)
    (from_ : regs 0 = out + word (24 * i)) (to_ : regs 2 = array + word (24 * i)) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 272, regs, f, heap, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + 301 ∧ t.fsBase = fs ∧
      Rehousing sp vec out src array n t.regs ∧ Relocated m t.mem out array n) := by
  obtain ⟨valid, ⟨pc, regs', f', heap', fs'⟩, path, pcE, tls, held', from', to', keep, header⟩ :=
    moveOne (f := f) (fs := fs) linked held from_ to_ (write.field (24 * i) 24 (by omega))
      (read.field (24 * i) 24 (by omega))
  dsimp only at pcE tls held' from' to' keep header
  subst fs'
  rw [Relocated.advanceSlot] at pcE from' to'
  have moved : Relocated m heap' out array (i + 1) :=
    prev.advanceMany apart more (by omega) keep header
  by_cases last : i + 1 = n
  · rw [ite_eq_left (by rw [last])] at pcE
    exact ⟨valid, _, path, pcE, rfl, held', last ▸ moved⟩
  · rw [ite_eq_right (mt (Relocated.sameSlotMany out (by omega) (by omega)).mp last)] at pcE
    subst pcE
    obtain ⟨-, w, rest, result⟩ := moveLoop (f := f') (linked.trace path) read write
      apart bound (by omega : i + 1 < n) moved held' from' to'
    exact ⟨valid, w, path.trans rest, result⟩
termination_by n - i

/-- The end behind the new header, computed from the last old header. -/
private theorem behindLast (some : 0 < n) (small : n ≤ 4000256) :
    ((out + (word (24 * n) + (18446744073709551592#64 + -out))) >>> 3) <<< 3 + 48#64 =
      word (24 * (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have back : out + (word (24 * (k + 1)) + (18446744073709551592#64 + -out)) = word (24 * k) := by
    rw [← BitVec.add_assoc (word _), BitVec.add_comm (word _ + _), ← BitVec.add_assoc,
      BitVec.add_right_neg, BitVec.zero_add, Nat.mul_succ, ← Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [back]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Counts.value (by omega),
    Counts.value (by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The old block is released. -/
private theorem moveRelease (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Rehousing sp vec out src array n r) (some : 0 < n) (small : n ≤ 4000256)
    (nonnull : out ≠ 0) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 301, r, f, m, fs⟩ (fun t => ∃ heap q,
      Calling (sp + 18446744073709551520#64) fs q heap (HeapService.delete).base
        (coreAMD64StackMoveBase + 338) t ∧ t.regs 7 = out ∧ t.regs 6 = word (24 * n) ∧
      (q 12 = vec ∧ q 14 = array ∧ q 15 = array + word (24 * grown n)) ∧
      readLE t.mem (sp + 18446744073709551528#64) 8 = array + word (24 * (n + 1)) ∧
      Changes (spots sp [(18446744073709551528#64, 8), (18446744073709551512#64, 8)]) m t.mem) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r3, r5, r6, r12, r13, r14, r15⟩ := held
  have null : (out == 0#64) = false := by simpa using nonnull
  x86_steps 3 linked ex room [r4, r3, r5, r6, r12, r13, r14, r15, beq_self_eq_true, null,
    Counts.span, Counts.distance, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
    fun _ _ => rfl⟩, rfl, rfl, ⟨r12, r14, r15⟩, ?_, by spot_changes⟩
  x86_norm [behindLast some small]

/-- The three pointers of the stack are replaced. -/
private theorem moveInstall (linked : MoveLinked p m) (_room : StackRoom p 65760 1856 0 sp)
    (vecAt : r 12 = vec) (block : r 14 = array) (stop : r 15 = array + word (24 * grown n))
    (last : r 0 = array + word (24 * (n + 1))) (write : UserSpan p.writable vec 24) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 343, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + 90 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  obtain ⟨linked, ex⟩ := linked
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have w16 : UserSpan p.writable (vec + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable vec 8 := by simpa using write.field 0 8 (by decide)
  have own : (vec, 24) ∈ [(vec, 24)] := by simp
  x86_steps 4 linked ex _room [vecAt, block, stop, last] 90
  refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, changes_field (changes_field
    (changes_first .refl own (by decide)) own 8#64 (by decide)) own 16#64 (by decide), ?_, ?_,
    StackReads.eight _ _ _⟩
  · simp (disch := decide) only [StackReads.topSkips, StackReads.eight]
  · exact (StackReads.skip _ _ (by decide)).trans (StackReads.eight _ _ _)

/-- After the release the end of the headers comes back from the frame. -/
theorem moveReplaced (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (vecAt : r 12 = vec) (block : r 14 = array)
    (stop : r 15 = array + word (24 * grown n))
    (spilled : readLE m (sp + 18446744073709551528#64) 8 = array + word (24 * (n + 1)))
    (write : UserSpan p.writable vec 24) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 338, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + 90 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (n + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  obtain ⟨image, ex⟩ := linked
  x86_steps 1 image ex room [top, spilled] 343
  rw [← top]
  exact moveInstall ⟨image, ex⟩ room vecAt block stop rfl write

/-- Without an old block nothing is released. -/
theorem moveNone (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Rehousing sp vec out src array 0 r) (null : out = 0) (last : r 0 = array + word 24)
    (write : UserSpan p.writable vec 24) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 317, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackMoveBase + 90 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = array + word (24 * (0 + 1)) ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown 0)) := by
  obtain ⟨image, ex⟩ := linked
  obtain ⟨r4, r3, r5, r6, r12, r13, r14, r15⟩ := held
  x86_steps 1 image ex room [r13, null, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte] 343
  exact moveInstall ⟨image, ex⟩ room r12 r14 r15 last write

/-- From the new block to the release of the old one, or to the end if there
was none. -/
theorem moveHeaders (linked : MoveLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551520#64) (at_ : r 3 = out + word (24 * n))
    (from_ : r 5 = src) (vecAt : r 12 = vec) (outAt : r 13 = out)
    (size : r 15 = word (24 * grown n)) (block : r 0 = array)
    (spilled : readLE m (sp + 18446744073709551528#64) 8 = word (24 * n))
    (vecRead : UserSpan p.readable vec 24)
    (cap : readLE m (vec + 16#64) 8 = out + word (24 * n))
    (write : UserSpan p.writable (array + word (24 * n)) 24)
    (source : UserSpan p.readable src 24) (clear : UserSpan p.writable src 24)
    (apartS : Apart (array + word (24 * n), 24) (src, 24)) (first : readLE m src 8 = a)
    (last : readLE m (src + 8#64) 8 = b) (stop : readLE m (src + 16#64) 8 = c) (small : n ≤ 4000256)
    (fill : UserSpan p.writable array (24 * n)) (read : UserSpan p.readable out (24 * n))
    (apart : DisjointRead array (24 * n) out (24 * n)) (null : n = 0 ↔ out = 0) :
    CheckedArrives p ⟨coreAMD64StackMoveBase + 400, r, f, m, fs⟩ (fun t => ∃ one two,
      Changes [(array + word (24 * n), 24), (src, 24)] m one ∧
      readLE one (array + word (24 * n)) 8 = a ∧
      readLE one (array + word (24 * n) + 8#64) 8 = b ∧
      readLE one (array + word (24 * n) + 16#64) 8 = c ∧ readLE one src 8 = 0 ∧
      Relocated one two out array n ∧
      if n = 0 then t.pc = coreAMD64StackMoveBase + 317 ∧ t.fsBase = fs ∧ t.mem = two ∧
        Rehousing sp vec out src array n t.regs ∧ t.regs 0 = array + word 24
      else ∃ q heap, Calling (sp + 18446744073709551520#64) fs q heap (HeapService.delete).base
          (coreAMD64StackMoveBase + 338) t ∧ t.regs 7 = out ∧ t.regs 6 = word (24 * n) ∧
        (q 12 = vec ∧ q 14 = array ∧ q 15 = array + word (24 * grown n)) ∧
        readLE t.mem (sp + 18446744073709551528#64) 8 = array + word (24 * (n + 1)) ∧
        Changes (spots sp [(18446744073709551528#64, 8), (18446744073709551512#64, 8)]) two
          t.mem) := by
  obtain ⟨valid, ⟨pc1, r1, f1, one, fs1⟩, path1, pcE, tls, held, none', some', keep, h0, h8, h16,
    zero⟩ := moveStart (f := f) (fs := fs) linked room top at_ from_ vecAt outAt size block spilled
      vecRead cap write source clear apartS first last stop small
  dsimp only at *
  subst tls
  by_cases none : n = 0
  · rw [ite_eq_left none] at pcE
    refine ⟨valid, _, path1, one, one, keep, h0, h8, h16, zero, ?_, ?_⟩
    · subst none
      exact ⟨fun _ _ _ => rfl, by simp⟩
    · rw [ite_eq_left none]
      exact ⟨pcE, rfl, rfl, held, none' none⟩
  rw [ite_eq_right none] at pcE
  subst pcE
  have zeroAdd (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
  obtain ⟨-, ⟨pc2, r2, f2, two, fs2⟩, path2, pcE, tls, held, moved⟩ := moveLoop (m := one)
    (f := f1) (fs := fs1) (i := 0) (linked.trace path1) read fill apart small (by omega)
    ⟨fun _ _ _ => rfl, by simp⟩ held ((some' none).1.trans (zeroAdd _).symm)
    ((some' none).2.trans (zeroAdd _).symm)
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path3, heap, q, rest⟩ := moveRelease (f := f2) (fs := fs2)
    ((linked.trace path1).trace path2) room held (by omega) small (fun eq => none (null.mpr eq))
  exact ⟨valid, t, path1.trans (path2.trans path3), one, two, keep, h0, h8, h16, zero, moved, by
    rw [ite_eq_right none]; exact ⟨q, heap, rest⟩⟩

end BtcLean.Impl.ISA.X86.Interpreter
