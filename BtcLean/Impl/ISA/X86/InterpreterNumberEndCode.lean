import BtcLean.Impl.ISA.X86.InterpreterNumberGrowCode

/-!
  # The sign of a script number on x86-64

  After the last byte of the magnitude the function tests its high bit. If
  the bit is free, it takes the sign. Otherwise the function appends one
  more byte for the sign, which may need a larger block.

  Checked claims:
  * A positive number with a free high bit keeps its bytes.
  * A negative number with a free high bit gets that bit.
  * The extra byte is zero or 0x80.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp dst d : Word} {r g : Nat → Word}
  {f : Flags} {len cap : Nat} {v : Int} {top : UInt8}

/-- The function has written the header of the result. -/
def NumberHeader (fs sp dst d : Word) (len cap : Nat) (t : State) : Prop :=
  t.pc = coreAMD64ScriptNumBase + 58 ∧ t.fsBase = fs ∧
    t.regs 4 = sp + 18446744073709551488#64 ∧ t.regs 12 = dst ∧ readLE t.mem dst 8 = d ∧
    readLE t.mem (dst + 8#64) 8 = d + word len ∧ readLE t.mem (dst + 16#64) 8 = d + word cap

/-- The value of a small number as a signed word. -/
theorem ofInt_small (small : v.natAbs < 2 ^ 32) : (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The test for room. -/
theorem notFull (some : len < cap) (limit : cap ≤ 8) :
    (d + word len == d + word cap) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have eq := congrArg (fun x => x - d) eq
  simp only [Counts.span] at eq
  have := congrArg BitVec.toNat eq
  rw [Counts.value (by omega), Counts.value (by omega)] at this
  omega

/-- The place of the last byte. -/
private theorem before (some : 0 < len) :
    d + word len + 18446744073709551615#64 = d + word (len - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by omega⟩
  rw [← Counts.add, BitVec.add_assoc, BitVec.add_assoc]
  exact congrArg (d + ·) (BitVec.add_zero _)

/-- The test of the high bit. -/
private theorem highBit (b : BitVec 8) : decide (((BitVec.signExtend 64 (BitVec.truncate 8
    (BitVec.zeroExtend 64 b))).truncate 32).toInt < 0) = decide (128 ≤ b.toNat) := by
  revert b
  decide +kernel

/-- The tests on the last byte and on the sign of the number. -/
theorem numberLast (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Digits sp dst d len cap r) (some : 0 < len) (small : v.natAbs < 2 ^ 32)
    (value : readLE m (sp + 18446744073709551496#64) 8 = BitVec.ofInt 64 v)
    (last : m (d + word (len - 1)) = top.toBitVec)
    (read : UserSpan p.readable (d + word (len - 1)) 1) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 320, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ScriptNumBase + (if top.toNat < 128 then if v < 0 then 440 else 340
        else 472) ∧ t.fsBase = fs ∧ Digits sp dst d len cap t.regs ∧
      t.regs 0 = top.toBitVec.zeroExtend 64 ∧ t.mem = m) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have place := before (d := d) some
  rw [BitVec.add_assoc] at place
  have byte : readLE m (d + word (len - 1)) 1 = top.toBitVec.zeroExtend 64 := by
    rw [← last]
    simp [readLE]
  have bit : top.toBitVec.toNat = top.toNat := rfl
  have signed : decide ((BitVec.ofInt 64 v).toInt < 0) = decide (v < 0) := by rw [ofInt_small small]
  by_cases high : top.toNat < 128
  · have free : decide (128 ≤ top.toNat) = false := decide_eq_false (by omega)
    by_cases neg : v < 0
    · rw [decide_eq_true neg] at signed
      x86_steps 2 linked ex room [r4, r1, place, byte, value, highBit, bit, free, signed,
        Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero] 340 440 472
      exact ⟨by dsimp only; decide, _, .refl, by simp [high, neg], rfl, ⟨r4, r12, r15, r1, r5⟩,
        rfl, rfl⟩
    · rw [decide_eq_false neg] at signed
      x86_steps 2 linked ex room [r4, r1, place, byte, value, highBit, bit, free, signed,
        Bool.false_eq_true, ↓reduceIte] 340 440 472
      exact ⟨by dsimp only; decide, _, .refl, by simp [high, neg], rfl, ⟨r4, r12, r15, r1, r5⟩,
        rfl, rfl⟩
  · have free : decide (128 ≤ top.toNat) = true := decide_eq_true (by omega)
    x86_steps 1 linked ex room [r4, r1, place, byte, value, highBit, bit, free,
      Bool.false_eq_true, ↓reduceIte] 340 440 472
    refine ⟨by dsimp only; decide, _, .refl, by simp [high], rfl, ⟨r4, r12, r15, r1, r5⟩, rfl, rfl⟩

/-- The header of the result. -/
theorem numberInstallLast (linked : NumberLinked p m) (held : Digits sp dst d len cap r)
    (write : UserSpan p.writable dst 24) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 340, r, f, m, fs⟩ (fun t =>
      NumberHeader fs sp dst d len cap t ∧ Changes [(dst, 24)] m t.mem) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have w16 : UserSpan p.writable (dst + 16#64) 8 := write.field 16 8 (by decide)
  have w8 : UserSpan p.writable (dst + 8#64) 8 := write.field 8 8 (by decide)
  have w0 : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have own : (dst, 24) ∈ [(dst, 24)] := by simp
  x86_steps 4 linked ex w0 [r12, r15, r1, r5] 58
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, r4, r12, ?_, ?_, ?_⟩,
    changes_field (changes_field (changes_first .refl own (by decide)) own 8#64 (by decide)) own
      16#64 (by decide)⟩
  all_goals simp (disch := decide) only [StackReads.skip, StackReads.topSkips,
    StackReads.eight]

/-- A header and one byte of a block do not affect each other. -/
private theorem header_byte {x : Word} (away : Apart (dst, 24) (x, 1)) :
    (∀ (o v : Word) (h : Memory), o.toNat + 8 ≤ 24 → storeLE 8 h (dst + o) v x = h x) ∧
    (∀ (v : Word) (h : Memory), storeLE 8 h dst v x = h x) ∧
    (∀ (o v : Word) (h : Memory), o.toNat + 8 ≤ 24 →
      readLE (storeLE 1 h x v) (dst + o) 8 = readLE h (dst + o) 8) ∧
    ∀ (v : Word) (h : Memory), readLE (storeLE 1 h x v) dst 8 = readLE h dst 8 := by
  have one (o v : Word) (h : Memory) (fit : o.toNat + 8 ≤ 24) :
      storeLE 8 h (dst + o) v x = h x := by
    have gap := away.reads.storeField o.toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    simpa [Btcd.RiscV.readByte] using congrArg (BitVec.truncate 8) (gap.read_store h v)
  have two (o v : Word) (h : Memory) (fit : o.toNat + 8 ≤ 24) :
      readLE (storeLE 1 h x v) (dst + o) 8 = readLE h (dst + o) 8 := by
    have gap := away.symm.reads.field o.toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    exact gap.read_store h v
  exact ⟨one, fun v h => by simpa using one 0 v h (by decide), two,
    fun v h => by simpa using two 0 v h (by decide)⟩

/-- The high bit of the last byte. -/
private theorem withSign (small : top.toNat < 128) : ((((top.toBitVec.zeroExtend 64 |||
    18446744073709551488#64).truncate 32).zeroExtend 64).truncate 8 : BitVec 8) =
    (top + 0x80).toBitVec := by
  have all : ∀ b : BitVec 8, b.toNat < 128 → ((((b.zeroExtend 64 |||
      18446744073709551488#64).truncate 32).zeroExtend 64).truncate 8 : BitVec 8) = b + 128#8 := by
    decide +kernel
  exact all top.toBitVec small

/-- A negative number with a free high bit. -/
theorem numberNegate (linked : NumberLinked p m) (held : Digits sp dst d len cap r)
    (some : 0 < len) (byte : r 0 = top.toBitVec.zeroExtend 64) (small : top.toNat < 128)
    (write : UserSpan p.writable dst 24) (space : UserSpan p.writable (d + word (len - 1)) 1)
    (away : Apart (dst, 24) (d + word (len - 1), 1)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 440, r, f, m, fs⟩ (fun t =>
      NumberHeader fs sp dst d len cap t ∧
      Changes [(dst, 24), (d + word (len - 1), 1)] m t.mem ∧
      t.mem (d + word (len - 1)) = (top + 0x80).toBitVec) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have w16 : UserSpan p.writable (dst + 16#64) 8 := write.field 16 8 (by decide)
  have w8 : UserSpan p.writable (dst + 8#64) 8 := write.field 8 8 (by decide)
  have w0 : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have place := before (d := d) some
  rw [BitVec.add_assoc] at place
  have one : (dst, 24) ∈ [(dst, 24), (d + word (len - 1), 1)] := by simp
  have two : (d + word (len - 1), 1) ∈ [(dst, 24), (d + word (len - 1), 1)] := by simp
  obtain ⟨keep, keep0, past, past0⟩ := header_byte away
  x86_steps 5 linked ex w0 [r12, r15, r1, r5, place, byte] 58
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, r4, r12, ?_, ?_, ?_⟩,
    changes_field (changes_field (changes_first (changes_first .refl one (by decide)) two
      (by decide)) one 8#64 (by decide)) one 16#64 (by decide), ?_⟩
  · simp (disch := decide) only [StackReads.topSkips, past0, StackReads.eight]
  · simp (disch := decide) only [StackReads.skip, StackReads.eight]
  · simp (disch := decide) only [StackReads.eight]
  · simp (disch := decide) only [keep]
    exact (heapByte _ _).trans (withSign small)

/-- The byte that holds only the sign. -/
def signByte (v : Int) : UInt8 := if v < 0 then 0x80 else 0

/-- The sign as a word. -/
private theorem signWord (small : v.natAbs < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofInt 64 v >>> 63 <<< 7)) =
      (signByte v).toBitVec.zeroExtend 64 := by
  have all : ∀ b : Bool, BitVec.zeroExtend 64 (BitVec.truncate 32
      ((if b then 1#64 else 0#64) <<< 7)) = (if b then 128#8 else 0#8).zeroExtend 64 := by decide
  have shift : BitVec.ofInt 64 v >>> 63 = if decide (v < 0) then 1#64 else 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
    by_cases neg : v < 0
    · simp only [neg, decide_true, ite_true, BitVec.toNat_ofNat]
      omega
    · simp only [neg, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      omega
  rw [shift, all, signByte]
  by_cases neg : v < 0 <;> simp [neg]

/-- The extra byte with room in the block. -/
theorem numberSign (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Digits sp dst d len cap r) (some : len < cap) (limit : cap ≤ 8)
    (small : v.natAbs < 2 ^ 32)
    (value : readLE m (sp + 18446744073709551496#64) 8 = BitVec.ofInt 64 v)
    (write : UserSpan p.writable dst 24) (space : UserSpan p.writable (d + word len) 1)
    (away : Apart (dst, 24) (d + word len, 1)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 472, r, f, m, fs⟩ (fun t =>
      NumberHeader fs sp dst d (len + 1) cap t ∧
      Changes [(dst, 24), (d + word len, 1)] m t.mem ∧
      t.mem (d + word len) = (signByte v).toBitVec) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have w16 : UserSpan p.writable (dst + 16#64) 8 := write.field 16 8 (by decide)
  have w8 : UserSpan p.writable (dst + 8#64) 8 := write.field 8 8 (by decide)
  have w0 : UserSpan p.writable dst 8 := by simpa using write.field 0 8 (by decide)
  have one : (dst, 24) ∈ [(dst, 24), (d + word len, 1)] := by simp
  have two : (d + word len, 1) ∈ [(dst, 24), (d + word len, 1)] := by simp
  obtain ⟨keep, keep0, past, past0⟩ := header_byte away
  have full := notFull (d := d) some limit
  x86_steps 6 linked ex room [r4, r12, r15, r1, r5, value, signWord small, full,
    Bool.false_eq_true, ↓reduceIte] 58
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, r4, r12, ?_, ?_, ?_⟩,
    changes_field (changes_field (changes_first (changes_first .refl two (by decide)) one
      (by decide)) one 8#64 (by decide)) one 16#64 (by decide), ?_⟩
  · simp (disch := decide) only [StackReads.topSkips, StackReads.eight]
  · simp (disch := decide) only [StackReads.skip, StackReads.eight, advance]
  · simp (disch := decide) only [StackReads.eight]
  · simp (disch := decide) only [keep, keep0]
    exact (heapByte _ _).trans (by simp)

/-- The slots that hold values while the sign byte is appended to a full
block. -/
def signSlots : List (Word × Nat) :=
  [(18446744073709551480#64, 8), (18446744073709551488#64, 8), (18446744073709551496#64, 8)]

/-- The larger block is ready for the header of the result. -/
def SignReady (fs sp dst : Word) (len cap : Nat) (d : Word) (t : State) : Prop :=
  t.pc = coreAMD64ScriptNumBase + 340 ∧ t.fsBase = fs ∧ Digits sp dst d (len + 1) cap t.regs

/-- The old block is released and the new one takes its place. -/
private theorem signRelease {new : Word} (linked : NumberLinked p m)
    (room : StackRoom p 65760 1856 0 sp) (r4 : r 4 = sp + 18446744073709551488#64)
    (r13 : r 13 = word (grown len)) (r5 : r 5 = d + word len) (r12 : r 12 = dst)
    (r15 : r 15 = d) (zero : r 0 = new)
    (place : readLE m (sp + 18446744073709551488#64) 8 = new + word (len + 1)) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 641, r, f, m, fs⟩ (fun t => ∃ heap q,
      Changes (spots sp signSlots) m t.mem ∧
      Calling (sp + 18446744073709551488#64) fs q heap (HeapService.delete).base
        (coreAMD64ScriptNumBase + 671) t ∧ t.regs 7 = d ∧ t.regs 6 = word len ∧
      ∀ w, CallSite (sp + 18446744073709551488#64) fs q (coreAMD64ScriptNumBase + 671) w →
        Spills signSlots sp t.mem w.mem → NumberLinked p w.mem →
        CheckedArrives p w (fun t3 => Changes (spots sp signSlots) w.mem t3.mem ∧
          SignReady fs sp dst len (grown len) new t3)) := by
  obtain ⟨linked, ex⟩ := linked
  x86_steps 3 linked ex room [r4, r13, r5, r15, zero, place, Counts.span, Counts.distance]
  refine ⟨by dsimp only; decide, _, .refl, _, _, by spot_changes,
    ⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
      by rw [linkSlot_eq, BitVec.add_assoc]; rfl, fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro w site spills linked
  obtain ⟨pcW, r', f, m1, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have block : readLE m1 (sp + 18446744073709551496#64) 8 = new :=
    (spills (18446744073709551496#64, 8) (by simp [signSlots])).trans (by x86_norm [zero])
  have next : readLE m1 (sp + 18446744073709551488#64) 8 = new + word (len + 1) :=
    (spills (18446744073709551488#64, 8) (by simp [signSlots])).trans (by x86_norm [zero])
  have grownAt : r' 13 = word (grown len) := regs.2.2.2.1.trans r13
  have twelve : r' 12 = dst := regs.2.2.1.trans r12
  obtain ⟨linked, ex⟩ := linked
  x86_steps 2 linked ex room [top, block, next, grownAt, twelve] 340
  exact ⟨by dsimp only; decide, _, .refl, .refl, rfl, rfl, top, twelve, rfl, rfl, rfl⟩

/-- The code after the request for the sign byte. -/
private theorem signAppend (room : StackRoom p 65760 1856 0 sp) {q : Nat → Word}
    (regs : q 3 = (signByte v).toBitVec.zeroExtend 64 ∧ q 5 = d + word len ∧ q 12 = dst ∧
      q 13 = word (grown len) ∧ q 14 = word len ∧ q 15 = d) (some : 0 < len) (limit : len ≤ 4) :
    GrowthCode p fs sp d len (signByte v) signSlots q m
      (coreAMD64ScriptNumBase + 589) (coreAMD64ScriptNumBase + 641)
      (coreAMD64ScriptNumBase + 671) (SignReady fs sp dst len (grown len)) := by
  intro w site spills linked write away
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := regs
  obtain ⟨pcW, r, f, m1, fsW⟩ := w
  obtain ⟨pc, r4, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := calleeSaved_all.mp kept
  rw [q3] at r3
  rw [q5] at r5
  rw [q12] at r12
  rw [q13] at r13
  rw [q14] at r14
  rw [q15] at r15
  obtain ⟨linked, ex⟩ := linked
  have none := Counts.same (n := len) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl, decide_eq_false (by omega)] at none
  have positive : decide (0 < (word len).toInt) = true := by
    rw [countSign (by omega)]
    exact decide_eq_true (by omega)
  x86_steps 4 linked ex room [r4, r3, r5, r12, r13, r14, r15, none, positive, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte] 340
  refine ⟨by dsimp only; decide, _, .refl, heapFirst (by spot_changes), ?_, ?_⟩
  · refine (heapKept away _ _ _ (by decide)).trans ((heapKept away _ _ _ (by decide)).trans
      ((heapByte _ _).trans ?_))
    simp
  rw [ite_eq_right (by omega)]
  refine ⟨_, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
    fun _ _ => rfl⟩, rfl, rfl, rfl, ?_⟩
  intro w site at_ spills linked
  obtain ⟨pcW, r', f, m2, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  refine signRelease linked room top (regs.2.2.2.1.trans r13) (regs.2.1.trans r5)
    (regs.2.2.1.trans r12) (regs.2.2.2.2.2.trans r15) at_
    ((spills (18446744073709551488#64, 8) (by simp [signSlots])).trans ?_)
  x86_norm [advance]

/-- The extra byte and a full block. -/
theorem numberSignGrow (linked : NumberLinked p m) (room : StackRoom p 65760 1856 0 sp)
    (held : Digits sp dst d len len r) (some : 0 < len) (limit : len ≤ 4)
    (small : v.natAbs < 2 ^ 32)
    (value : readLE m (sp + 18446744073709551496#64) 8 = BitVec.ofInt 64 v) :
    CheckedArrives p ⟨coreAMD64ScriptNumBase + 472, r, f, m, fs⟩ (fun t => ∃ heap q,
      Calling (sp + 18446744073709551488#64) fs q heap (HeapService.new).base
        (coreAMD64ScriptNumBase + 589) t ∧ t.regs 7 = word (grown len) ∧
      Changes (spots sp signSlots) m t.mem ∧
      GrowthCode p fs sp d len (signByte v) signSlots q t.mem
        (coreAMD64ScriptNumBase + 589) (coreAMD64ScriptNumBase + 641)
        (coreAMD64ScriptNumBase + 671) (SignReady fs sp dst len (grown len))) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r4, r12, r15, r1, r5⟩ := held
  have huge : (word len == 9223372036854775807#64) = false := by
    have := Counts.same (n := len) (k := 9223372036854775807) (by omega) (by decide)
    rw [show word 9223372036854775807 = 9223372036854775807#64 from rfl] at this
    rw [this]
    simp
    omega
  have none := Counts.same (n := len) (k := 0) (by omega) (by decide)
  rw [show word 0 = 0#64 from rfl, decide_eq_false (by omega)] at none
  obtain ⟨twice, most, carry⟩ := doubled some limit
  have size : grown len = 2 * len := by unfold grown; omega
  x86_steps 4 linked ex room [r4, r12, r1, r5, r15, value, signWord small, none, huge,
    beq_self_eq_true, Bool.not_true, Bool.not_false, Counts.span, Counts.distance,
    Bool.false_eq_true, ↓reduceIte, twice, most, carry, true_and, put_apply,
    OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
  refine ⟨by dsimp only; decide, _, .refl, _, _, ⟨by dsimp only [HeapService.base]; decide, rfl,
    by rw [linkSlot_eq, BitVec.add_assoc]; rfl, by rw [linkSlot_eq, BitVec.add_assoc]; rfl,
    fun _ _ => rfl⟩, congrArg word size.symm, by spot_changes,
    signAppend room ⟨rfl, r5, r12, congrArg word size.symm, rfl, r15⟩ some limit⟩

end BtcLean.Impl.ISA.X86.Interpreter
