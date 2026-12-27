import BtcLean.Impl.ISA.RV64.CoreEvalNumberGrowCode

/-!
  # The sign of a script number on RV64

  After the last byte of the magnitude the function tests its high bit. If
  the bit is free, it takes the sign. Otherwise the function appends one
  more byte for the sign, which may need a larger block.

  Checked claims:
  * A positive number with a free high bit keeps its bytes.
  * A negative number with a free high bit gets that bit.
  * The extra byte is zero or 0x80.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp dst d cell x : Word} {r g : Nat → Word}
  {len cap : Nat} {v : Int} {top : UInt8}

/-- The larger block is ready for the header of the result. -/
def SignReady (g : Nat → Word) (sp dst cell : Word) (len cap : Nat) (d : Word) (t : State) : Prop :=
  t.pc = coreRV64ScriptNumBase + 252 ∧
    ∃ x, Regs (digitsLive g sp dst cell x d (len + 1) cap) t.regs

/-- The function has written the header of the result. -/
def WriterHeader (g : Nat → Word) (sp dst cell d : Word) (len cap : Nat) (t : State) : Prop :=
  t.pc = coreRV64ScriptNumBase + 60 ∧ (∃ x, Regs (digitsLive g sp dst cell x d len cap) t.regs) ∧
    readLE t.mem dst 8 = d ∧ readLE t.mem (dst + 8#64) 8 = d + word len ∧
    readLE t.mem (dst + 16#64) 8 = d + word cap

/-- The value of a small number as a signed word. -/
theorem ofInt_small (small : v.natAbs < 2 ^ 32) : (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- The place of the last byte. -/
private theorem before (some : 0 < len) :
    d + (word len + 18446744073709551615#64) = d + word (len - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by omega⟩
  rw [← X86.Counts.add, BitVec.add_assoc]
  exact congrArg (d + ·) (BitVec.add_zero _)

/-- The test of the high bit. -/
private theorem highBit (b : BitVec 8) :
    decide ((BitVec.signExtend 64 ((BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 b) <<< 24))).sshiftRight 24) : Word).toInt <
      (0#64 : Word).toInt) = decide (128 ≤ b.toNat) := by
  revert b
  decide +kernel

/-- The tests on the last byte and on the sign of the number. -/
theorem numberLast (linked : WriterLinked p m)
    (held : Regs (digitsLive g sp dst cell (BitVec.ofInt 64 v) d len cap) r) (some : 0 < len)
    (small : v.natAbs < 2 ^ 32) (last : m (d + word (len - 1)) = top.toBitVec)
    (read : Span p.readable (d + word (len - 1)) 1) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 232, r, m⟩ (fun t =>
      t.pc = coreRV64ScriptNumBase + (if top.toNat < 128 then if v < 0 then 294 else 252
        else 316) ∧ Regs (digitsLive g sp dst cell (BitVec.ofInt 64 v) d len cap) t.regs ∧
      t.regs 15 = top.toBitVec.zeroExtend 64 ∧ t.mem = m) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  have place := before (d := d) some
  have byte : readLE m (d + word (len - 1)) 1 = top.toBitVec.zeroExtend 64 := by
    rw [← last]
    simp [readLE]
  have here : DataAccess p.readable (d + word (len - 1)) 1 := ⟨Nat.mod_one _, read⟩
  have test := highBit top.toBitVec
  have bit : top.toBitVec.toNat = top.toNat := rfl
  have signed : decide ((BitVec.ofInt 64 v).toInt < (0#64 : Word).toInt) = decide (v < 0) := by
    rw [ofInt_small small]
    rfl
  by_cases high : top.toNat < 128
  · have free : decide (128 ≤ top.toNat) = false := decide_eq_false (by omega)
    by_cases neg : v < 0
    · rw [decide_eq_true neg] at signed
      rv_steps 2 linked ex linked [r8, r20, place, byte, test, bit, free, signed] 252 294 316
      refine ⟨_, .refl, by simp [high, neg], ?_, rfl, rfl⟩
      simp [Regs, digitsLive, put_apply, *]
    · rw [decide_eq_false neg] at signed
      rv_steps 2 linked ex linked [r8, r20, place, byte, test, bit, free, signed] 252 294 316
      refine ⟨_, .refl, by simp [high, neg], ?_, rfl, rfl⟩
      simp [Regs, digitsLive, put_apply, *]
  · have free : decide (128 ≤ top.toNat) = true := decide_eq_true (by omega)
    rv_steps 1 linked ex linked [r8, r20, place, byte, test, bit, free] 252 294 316
    refine ⟨_, .refl, by simp [high], ?_, rfl, rfl⟩
    simp [Regs, digitsLive, put_apply, *]

/-- The header of the result. -/
theorem numberInstallLast (linked : WriterLinked p m)
    (held : Regs (digitsLive g sp dst cell x d len cap) r)
    (write : Span p.writable dst 24) (level : dst.toNat % 8 = 0) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 252, r, m⟩ (fun t =>
      WriterHeader g sp dst cell d len cap t ∧ Changes [(dst, 24)] m t.mem) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  have w8 := field_access write level 8#64 8 (by decide) (by decide)
  have w16 := field_access write level 16#64 8 (by decide) (by decide)
  have w0 := first_access write level 8 (by decide) (by decide)
  rv_steps 4 linked ex linked [r8, r18, r19, r22] 60
  refine ⟨_, .refl, ⟨rfl, ⟨x, ?_⟩, ?_, ?_, ?_⟩, by rv_fields⟩
  · simpa [Regs, digitsLive, put_apply] using held
  all_goals rv_norm [r22]

/-- A header and one byte of a block do not affect each other. -/
private theorem header_byte {a : Word} (away : Apart (dst, 24) (a, 1)) :
    (∀ (o v : Word) (h : Memory), o.toNat + 8 ≤ 24 → storeLE 8 h (dst + o) v a = h a) ∧
    (∀ (v : Word) (h : Memory), storeLE 8 h dst v a = h a) := by
  have one (o v : Word) (h : Memory) (fit : o.toNat + 8 ≤ 24) :
      storeLE 8 h (dst + o) v a = h a := by
    have gap := away.reads.storeField o.toNat 8 fit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    simpa [Btcd.RiscV.readByte] using congrArg (BitVec.truncate 8) (gap.read_store h v)
  exact ⟨one, fun v h => by simpa using one 0 v h (by decide)⟩

/-- The high bit of the last byte. -/
private theorem withSign (small : top.toNat < 128) : ((top.toBitVec.zeroExtend 64 |||
    18446744073709551488#64).truncate 8 : BitVec 8) = (top + 0x80).toBitVec := by
  have all : ∀ b : BitVec 8, b.toNat < 128 → ((b.zeroExtend 64 |||
      18446744073709551488#64).truncate 8 : BitVec 8) = b + 128#8 := by
    decide +kernel
  exact all top.toBitVec small

/-- A negative number with a free high bit. -/
theorem numberNegate (linked : WriterLinked p m)
    (held : Regs (digitsLive g sp dst cell x d len cap) r)
    (some : 0 < len) (byte : r 15 = top.toBitVec.zeroExtend 64) (free : top.toNat < 128)
    (write : Span p.writable dst 24) (level : dst.toNat % 8 = 0)
    (space : Span p.writable (d + word (len - 1)) 1)
    (away : Apart (dst, 24) (d + word (len - 1), 1)) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 294, r, m⟩ (fun t =>
      WriterHeader g sp dst cell d len cap t ∧
      Changes [(d + word (len - 1), 1), (dst, 24)] m t.mem ∧
      t.mem (d + word (len - 1)) = (top + 0x80).toBitVec) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  have w8 := field_access write level 8#64 8 (by decide) (by decide)
  have w16 := field_access write level 16#64 8 (by decide) (by decide)
  have w0 := first_access write level 8 (by decide) (by decide)
  have here : DataAccess p.writable (d + word (len - 1)) 1 := ⟨Nat.mod_one _, space⟩
  have place := before (d := d) some
  obtain ⟨keep, keep0⟩ := header_byte away
  rv_steps 5 linked ex linked [r8, r18, r19, r22, byte, place] 60
  refine ⟨_, .refl, ⟨rfl, ⟨x, ?_⟩, ?_, ?_, ?_⟩, storeLE_changes.wider.trans
    (Changes.behind (by rv_fields)), ?_⟩
  · simpa [Regs, digitsLive, put_apply] using held
  iterate 3 rv_norm [r22]
  · simp (disch := decide) only [keep, keep0]
    exact (heapByte _ _).trans (withSign free)

/-- The byte that holds only the sign. -/
def signByte (v : Int) : UInt8 := if v < 0 then 0x80 else 0

/-- The sign as a word. -/
private theorem signWord (small : v.natAbs < 2 ^ 32) :
    BitVec.ofInt 64 v >>> 63 <<< 7 = (signByte v).toBitVec.zeroExtend 64 := by
  have all : ∀ b : Bool, (if b then 1#64 else 0#64) <<< 7 =
      (if b then 128#8 else 0#8).zeroExtend 64 := by decide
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
theorem numberSign (linked : WriterLinked p m)
    (held : Regs (digitsLive g sp dst cell (BitVec.ofInt 64 v) d len cap) r) (some : len < cap)
    (limit : cap ≤ 8) (small : v.natAbs < 2 ^ 32) (write : Span p.writable dst 24)
    (level : dst.toNat % 8 = 0) (space : Span p.writable (d + word len) 1)
    (away : Apart (dst, 24) (d + word len, 1)) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 316, r, m⟩ (fun t =>
      WriterHeader g sp dst cell d (len + 1) cap t ∧
      Changes [(d + word len, 1), (dst, 24)] m t.mem ∧
      t.mem (d + word len) = (signByte v).toBitVec) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  have w8 := field_access write level 8#64 8 (by decide) (by decide)
  have w16 := field_access write level 16#64 8 (by decide) (by decide)
  have w0 := first_access write level 8 (by decide) (by decide)
  have here : DataAccess p.writable (d + word len) 1 := ⟨Nat.mod_one _, space⟩
  obtain ⟨keep, keep0⟩ := header_byte away
  have full := notFull (d := d) some limit
  rv_steps 6 linked ex linked [r8, r18, r19, r20, r22, signWord small, full, advance] 60 356
  refine ⟨_, .refl, ⟨rfl, ⟨(signByte v).toBitVec.zeroExtend 64, ?_⟩, ?_, ?_, ?_⟩,
    storeLE_changes.wider.trans (Changes.behind (by rv_fields)), ?_⟩
  · simp [Regs, digitsLive, put_apply, *]
  iterate 3 rv_norm [r22]
  · simp (disch := decide) only [keep, keep0]
    exact (heapByte _ _).trans (by simp)

/-- The registers during the calls that append the sign byte. -/
private def signLive (g : Nat → Word) (sp dst cell x d : Word) (len : Nat) :
    List (Nat × Word) :=
  [(2, sp + 18446744073709551472#64), (3, g 3), (4, g 4), (9, word len), (18, dst),
    (19, d + word len), (20, x), (22, d), (23, cell), (24, word (grown len))]

/-- These registers after a call. -/
private theorem sign_all {g' : Nat → Word} (held : Regs (signLive g sp dst cell x d len) g')
    (kept : ∀ j ∈ saved, r j = g' j) (top : r 2 = sp + 18446744073709551472#64) :
    r 2 = sp + 18446744073709551472#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 9 = word len ∧ r 18 = dst ∧
      r 19 = d + word len ∧ r 20 = x ∧ r 22 = d ∧ r 23 = cell ∧ r 24 = word (grown len) := by
  simp only [Regs, signLive, List.forall_mem_cons] at held
  simp only [saved, List.forall_mem_cons] at kept
  obtain ⟨-, h3, h4, h9, h18, h19, h20, h22, h23, h24, -⟩ := held
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, -⟩ := kept
  exact ⟨top, k3.trans h3, k4.trans h4, k9.trans h9, k18.trans h18, k19.trans h19, k20.trans h20,
    k22.trans h22, k23.trans h23, k24.trans h24⟩

/-- The code after the request for the sign byte. -/
private theorem signAppend {q : Nat → Word}
    (held : Regs (signLive g sp dst cell ((signByte v).toBitVec.zeroExtend 64) d len) q)
    (some : 0 < len) (limit : len ≤ 4) :
    GrowthCode p sp d len (signByte v) q (coreRV64ScriptNumBase + 392)
      (coreRV64ScriptNumBase + 436) (coreRV64ScriptNumBase + 450)
      (SignReady g sp dst cell len (grown len)) := by
  intro w site linked write away
  obtain ⟨pcW, r, m1⟩ := w
  obtain ⟨pc, top, kept⟩ := site
  dsimp only at *
  subst pc
  have all := sign_all held kept top
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r22, r23, r24⟩ := all
  obtain ⟨linked, ex⟩ := linked
  have here : DataAccess p.writable (r 10 + word len) 1 := ⟨Nat.mod_one _, write⟩
  have zero : (0#64 : Word).toInt = 0 := by decide
  have sign := countSign (len := len) (by omega)
  have next : word len + (1#64 + r 10) = r 10 + word (len + 1) := by
    rw [← advance, BitVec.add_comm (r 10), BitVec.add_assoc]
  have positive : (0 < len) = True := eq_true some
  rv_steps 3 linked ex linked [r9, r20, r22, next, zero, sign, positive, Int.natCast_pos]
  refine ⟨_, .refl, heapFirst .refl, (heapByte _ _).trans (by simp), ?_⟩
  rw [ite_eq_right (by omega)]
  refine ⟨_, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩, rfl, rfl,
    rfl, ?_⟩
  intro w site linked
  obtain ⟨pcW, r', m2⟩ := w
  obtain ⟨pc, top, kept'⟩ := site
  dsimp only at *
  subst pc
  have sixth (j : Nat) (mem : j ∈ saved) (ne8 : j ≠ 8) (ne21 : j ≠ 21) : r' j = r j := by
    rw [kept' j mem]
    have : ∀ j ∈ saved, j ≠ 1 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 15 := by decide
    simp [put_apply, this j mem, ne8, ne21]
  have block : r' 21 = r 10 := kept' 21 (by decide)
  have place : r' 8 = r 10 + word (len + 1) := kept' 8 (by decide)
  obtain ⟨linked, ex⟩ := linked
  have f19 := (sixth 19 (by decide) (by decide) (by decide)).trans r19
  have f22 := (sixth 22 (by decide) (by decide) (by decide)).trans r22
  rv_steps 1 linked ex linked [f19, f22, X86.Counts.distance]
  refine ⟨_, .refl, _, rfl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, top,
    fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro w site linked
  obtain ⟨pcW, r3', m3⟩ := w
  obtain ⟨pc, top2, kept2⟩ := site
  dsimp only at *
  subst pc
  have same (j : Nat) (mem : j ∈ saved) : r3' j = r' j := by
    rw [kept2 j mem]
    have : ∀ j ∈ saved, j ≠ 1 ∧ j ≠ 10 ∧ j ≠ 11 := by decide
    simp [put_apply, this j mem]
  have back (j : Nat) (mem : j ∈ saved) (ne8 : j ≠ 8) (ne21 : j ≠ 21) : r3' j = r j :=
    (same j mem).trans (sixth j mem ne8 ne21)
  have b3 := (back 3 (by decide) (by decide) (by decide)).trans r3
  have b4 := (back 4 (by decide) (by decide) (by decide)).trans r4
  have b8 := (same 8 (by decide)).trans place
  have b18 := (back 18 (by decide) (by decide) (by decide)).trans r18
  have b21 := (same 21 (by decide)).trans block
  have b23 := (back 23 (by decide) (by decide) (by decide)).trans r23
  have b24 := (back 24 (by decide) (by decide) (by decide)).trans r24
  obtain ⟨linked, ex⟩ := linked
  rv_steps 2 linked ex linked [b21, b24] 252
  refine ⟨_, .refl, .refl, rfl, r3' 20, ?_⟩
  simp [Regs, digitsLive, put_apply, *]

/-- The extra byte and a full block. -/
theorem numberSignGrow (linked : WriterLinked p m)
    (held : Regs (digitsLive g sp dst cell (BitVec.ofInt 64 v) d len len) r) (some : 0 < len)
    (limit : len ≤ 4) (small : v.natAbs < 2 ^ 32) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 316, r, m⟩ (fun t => ∃ q,
      Calling (sp + 18446744073709551472#64) q t.mem (HeapService.new).base
        (coreRV64ScriptNumBase + 392) t ∧ t.regs 10 = word (grown len) ∧ t.mem = m ∧
      GrowthCode p sp d len (signByte v) q (coreRV64ScriptNumBase + 392)
        (coreRV64ScriptNumBase + 436) (coreRV64ScriptNumBase + 450)
        (SignReady g sp dst cell len (grown len))) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  obtain ⟨twice, least, most, huge, zero⟩ := doubled some limit
  have size : grown len = 2 * len := by unfold grown; omega
  have half : (18446744073709551615#64 : Word) >>> 1 = signedMax := by decide
  rv_steps 6 linked ex linked [r8, r19, r20, r22, X86.Counts.distance, signWord small, half,
    beq_self_eq_true, huge, zero, twice, least, most]
  refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
    congrArg word size.symm, rfl, signAppend ?_ some limit⟩
  simp [Regs, signLive, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval
