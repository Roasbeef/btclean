import BtcLean.Impl.ISA.RV64.CoreEvalNumberCode

/-!
  # Script number bytes that need a larger block on RV64

  When the block is full, the function requests twice its size, stores the
  new byte, moves the older bytes and releases the old block. It has two
  copies of this code: one for a byte of the magnitude and one for the sign.
  Both follow the same sequence of calls.

  Checked claims:
  * A byte with room in the block is stored behind the others.
  * The request has twice the old size, and one byte if there was no block.
  * Each step passes the arguments that the next call needs.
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
  {len cap rest : Nat}

/-- The function keeps copies of its three pointers here. -/
def pointerSlots : List (Word × Nat) := [(18446744073709551472#64, 24)]

/-- The code around the three calls that append `byte` to the full block
`d` of `len` bytes. The first call returned the new block. `Q` holds at the
end for the address of that block. -/
def GrowthCode (p : Permissions) (sp d : Word) (len : Nat) (byte : UInt8) (q : Nat → Word)
    (b1 b2 b3 : Word) (Q : Word → State → Prop) : Prop :=
  ∀ w, CallSite (sp + 18446744073709551472#64) q b1 w → WriterLinked p w.mem →
    Span p.writable (w.regs 10 + word len) 1 →
    Apart (sp - BitVec.ofNat 64 65776, 67520) (w.regs 10 + word len, 1) →
    CheckedArrives p w (fun t =>
      Changes ((w.regs 10 + word len, 1) :: spots sp pointerSlots) w.mem t.mem ∧
      t.mem (w.regs 10 + word len) = byte.toBitVec ∧
      if len = 0 then Q (w.regs 10) t else
        ∃ q2, Calling (sp + 18446744073709551472#64) q2 t.mem (HeapService.move).base b2 t ∧
          t.regs 10 = w.regs 10 ∧ t.regs 11 = d ∧ t.regs 12 = word len ∧
          ∀ w2, CallSite (sp + 18446744073709551472#64) q2 b2 w2 → WriterLinked p w2.mem →
            CheckedArrives p w2 (fun t2 => ∃ q3, t2.mem = w2.mem ∧
              Calling (sp + 18446744073709551472#64) q3 t2.mem (HeapService.delete).base b3 t2 ∧
              t2.regs 10 = d ∧ t2.regs 11 = word len ∧
              ∀ w3, CallSite (sp + 18446744073709551472#64) q3 b3 w3 → WriterLinked p w3.mem →
                CheckedArrives p w3 (fun t3 => Changes (spots sp pointerSlots) w3.mem t3.mem ∧
                  Q (w.regs 10) t3)))

/-- The largest signed number, which the code compares with the size. -/
abbrev signedMax : Word := 9223372036854775807#64

/-- One more byte of the magnitude is in the block. -/
def ByteAdded (g : Nat → Word) (sp dst cell x : Word) (len cap rest : Nat) (d : Word)
    (t : State) : Prop :=
  t.pc = coreRV64ScriptNumBase + (if rest / 256 = 0 then 232 else 150) ∧
    Regs (digitsLive g sp dst cell x d (len + 1) cap) t.regs ∧ t.regs 9 = word (rest / 256) ∧
    t.regs 24 = signedMax

/-- The rest of the magnitude after a byte. -/
private theorem shifted (small : rest < 2 ^ 32) : word rest >>> 8 = word (rest / 256) ∧
    (word (rest / 256) == 0#64) = decide (rest / 256 = 0) ∧
    (word (rest / 256) != 0#64) = decide (rest / 256 ≠ 0) := by
  have same : (word (rest / 256) == 0#64) = decide (rest / 256 = 0) :=
    X86.Counts.same (k := 0) (by omega) (by decide)
  refine ⟨?_, same, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, X86.Counts.value (by omega), X86.Counts.value (by omega),
      Nat.shiftRight_eq_div_pow]
  · rw [bne, same, decide_not]

/-- The byte that is stored. -/
private theorem low_byte (small : rest < 2 ^ 32) :
    (word rest &&& 255#64).truncate 8 = (UInt8.ofNat (rest % 256)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    X86.Counts.value (show rest < 2 ^ 64 by omega), UInt8.toNat_toBitVec, UInt8.toNat_ofNat',
    show (255#64 : Word).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- One heap byte and then slots of the frame. -/
theorem heapFirst {sl : List (Word × Nat)} {a v : Word} {heap : Memory}
    (h : Changes (spots sp sl) (storeLE 1 m a v) heap) :
    Changes ((a, 1) :: spots sp sl) m heap :=
  (storeLE_changes.wider).trans h.behind

/-- The stored byte. -/
theorem heapByte (a v : Word) : (storeLE 1 m a v) a = v.truncate 8 := by
  simpa [word] using storeLE_byte (n := 1) (i := 0) m a v (by decide) (by decide)

/-- A store to the frame keeps it. -/
theorem heapKept {a : Word}
    (away : Apart (sp - BitVec.ofNat 64 65776, 67520) (a, 1)) (h : Memory) (o v : Word)
    (fit : (o + BitVec.ofNat 64 65776).toNat + 8 ≤ 67520) : storeLE 8 h (sp + o) v a = h a := by
  have := X86.StackReads.foreign (m := h) (v := v) away.reads o fit
  simpa [Btcd.RiscV.readByte] using congrArg (BitVec.truncate 8) this

/-- The place of the next byte. -/
theorem advance (d : Word) (len : Nat) : d + (word len + 1#64) = d + word (len + 1) :=
  congrArg (d + ·) (X86.Counts.add len 1)

/-- A small count is not negative. -/
theorem countSign (small : len < 2 ^ 32) : (word len).toInt = len := by
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [X86.Counts.value (by omega)]; omega),
    X86.Counts.value (by omega)]

/-- The test for room. -/
theorem notFull (some : len < cap) (limit : cap ≤ 8) :
    (d + word len == d + word cap) = false := by
  rw [beq_eq_false_iff_ne]
  intro eq
  have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp eq)
  rw [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
  omega

/-- The size of the larger block. -/
theorem doubled (some : 0 < len) (limit : len ≤ 4) : word len <<< 1 = word (2 * len) ∧
    decide ((word len).toNat ≤ (word (2 * len)).toNat) = true ∧
    decide ((word (2 * len)).toNat ≤ signedMax.toNat) = true ∧
    (word len == signedMax) = false ∧ (word len == 0#64) = false := by
  interval_cases len <;> decide

/-- A byte with room in the block. -/
theorem numberRoom (linked : WriterLinked p m) (room' : Room p 65776 1744 0 sp)
    (held : Regs (digitsLive g sp dst cell x d len cap) r) (nine : r 9 = word rest)
    (max : r 24 = signedMax) (small : rest < 2 ^ 32)
    (some : len < cap) (limit : cap ≤ 8) (write : Span p.writable (d + word len) 1)
    (away : Apart (sp - BitVec.ofNat 64 65776, 67520) (d + word len, 1)) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 150, r, m⟩ (fun t =>
      ByteAdded g sp dst cell x len cap rest d t ∧
      Changes ((d + word len, 1) :: spots sp pointerSlots) m t.mem ∧
      t.mem (d + word len) = (UInt8.ofNat (rest % 256)).toBitVec) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  have full := notFull (d := d) some limit
  have here : DataAccess p.writable (d + word len) 1 := ⟨Nat.mod_one _, write⟩
  obtain ⟨shift, last, -⟩ := shifted small
  rv_steps 4 linked ex room' [r2, r8, r19, nine, bne, full, shift, last, advance] 150 232
  refine ⟨_, .refl, ⟨?_, ?_, rfl, max⟩, heapFirst (by unfold pointerSlots; rv_spots), ?_⟩
  · by_cases none : rest / 256 = 0 <;> simp [none]
  · simp [Regs, digitsLive, put_apply, *]
  · exact (heapKept away _ _ _ (by decide)).trans ((heapByte _ _).trans (low_byte small))

/-- The registers during the calls that append a byte of the magnitude. -/
private def appendLive (g : Nat → Word) (sp dst cell x d : Word) (len rest : Nat) :
    List (Nat × Word) :=
  [(2, sp + 18446744073709551472#64), (3, g 3), (4, g 4), (9, word rest), (18, dst),
    (19, d + word len), (20, x), (21, word len), (22, d), (23, cell), (24, signedMax),
    (25, word (grown len)), (26, word rest &&& 255#64)]

/-- These registers after a call. -/
private theorem grow_all {g' : Nat → Word}
    (held : Regs (appendLive g sp dst cell x d len rest) g')
    (kept : ∀ j ∈ saved, r j = g' j) (top : r 2 = sp + 18446744073709551472#64) :
    r 2 = sp + 18446744073709551472#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 9 = word rest ∧ r 18 = dst ∧
      r 19 = d + word len ∧ r 20 = x ∧ r 21 = word len ∧ r 22 = d ∧ r 23 = cell ∧
      r 24 = signedMax ∧ r 25 = word (grown len) ∧ r 26 = word rest &&& 255#64 := by
  simp only [Regs, appendLive, List.forall_mem_cons] at held
  simp only [saved, List.forall_mem_cons] at kept
  obtain ⟨-, h3, h4, h9, h18, h19, h20, h21, h22, h23, h24, h25, h26, -⟩ := held
  obtain ⟨k3, k4, k8, k9, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, -⟩ := kept
  exact ⟨top, k3.trans h3, k4.trans h4, k9.trans h9, k18.trans h18, k19.trans h19, k20.trans h20,
    k21.trans h21, k22.trans h22, k23.trans h23, k24.trans h24, k25.trans h25, k26.trans h26⟩

/-- The new block is installed. -/
private theorem numberInstall {new : Word} (linked : WriterLinked p m)
    (room' : Room p 65776 1744 0 sp)
    (held : r 2 = sp + 18446744073709551472#64 ∧ r 3 = g 3 ∧ r 4 = g 4 ∧ r 9 = word rest ∧
      r 18 = dst ∧ r 19 = d + word len ∧ r 20 = x ∧ r 21 = word len ∧ r 22 = d ∧ r 23 = cell ∧
      r 24 = signedMax ∧ r 25 = word (grown len) ∧ r 26 = word rest &&& 255#64)
    (small : rest < 2 ^ 32) (block : r 27 = new) (place : r 8 = new + word (len + 1)) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 292, r, m⟩ (fun t =>
      Changes (spots sp pointerSlots) m t.mem ∧
        ByteAdded g sp dst cell x len (grown len) rest new t) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ := held
  obtain ⟨shift, -, last⟩ := shifted small
  by_cases more : rest / 256 = 0
  all_goals
    simp only [more, not_true_eq_false, not_false_eq_true, ne_eq, decide_true, decide_false] at last
    rv_steps 5 linked ex room' [r2, r9, r25, block, place, shift, last] 150 232
    refine ⟨_, .refl, by unfold pointerSlots; rv_spots, by simp [more], ?_, rfl, r24⟩
    simp [Regs, digitsLive, put_apply, *]

/-- The code after the request for a byte of the magnitude. -/
private theorem numberAppend (room' : Room p 65776 1744 0 sp) {q : Nat → Word}
    (held : Regs (appendLive g sp dst cell x d len rest) q) (small : rest < 2 ^ 32)
    (limit : len ≤ 4) (null : len = 0 ↔ d = 0) :
    GrowthCode p sp d len (UInt8.ofNat (rest % 256)) q
      (coreRV64ScriptNumBase + 192) (coreRV64ScriptNumBase + 278)
      (coreRV64ScriptNumBase + 292) (ByteAdded g sp dst cell x len (grown len) rest) := by
  intro w site linked write away
  obtain ⟨pcW, r, m1⟩ := w
  obtain ⟨pc, top, kept⟩ := site
  dsimp only at *
  subst pc
  have all := grow_all held kept top
  obtain ⟨r2, r3, r4, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ := all
  obtain ⟨linked, ex⟩ := linked
  have here : DataAccess p.writable (r 10 + word len) 1 := ⟨Nat.mod_one _, write⟩
  obtain ⟨shift, -, last⟩ := shifted small
  have zero : (0#64 : Word).toInt = 0 := by decide
  have sign := countSign (len := len) (by omega)
  have next : word len + (1#64 + r 10) = r 10 + word (len + 1) := by
    rw [← advance, BitVec.add_comm (r 10), BitVec.add_assoc]
  by_cases none : len = 0
  · have positive : (0 < len) = False := eq_false (by omega)
    have empty : (d != 0#64) = false := by simpa using null.mp none
    by_cases more : rest / 256 = 0
    all_goals
      simp only [more, not_true_eq_false, not_false_eq_true, ne_eq, decide_true, decide_false]
        at last
      rv_steps 7 linked ex room' [r2, r9, r21, r22, r25, r26, next, shift, last, zero, sign,
        positive, empty, Int.natCast_pos] 150 232
      refine ⟨_, .refl, heapFirst (by unfold pointerSlots; rv_spots), ?_, ?_⟩
      · exact (heapKept away _ _ _ (by decide)).trans ((heapKept away _ _ _ (by decide)).trans
          ((heapKept away _ _ _ (by decide)).trans ((heapByte _ _).trans (low_byte small))))
      · rw [ite_eq_left none]
        refine ⟨by simp [more], ?_, rfl, r24⟩
        simp [Regs, digitsLive, put_apply, *]
  · have positive : (0 < len) = True := eq_true (by omega)
    rv_steps 3 linked ex room' [r2, r9, r21, r22, r25, r26, next, zero, sign, positive,
      Int.natCast_pos]
    refine ⟨_, .refl, heapFirst .refl, (heapByte _ _).trans (low_byte small), ?_⟩
    rw [ite_eq_right none]
    refine ⟨_, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩, rfl, rfl,
      rfl, ?_⟩
    intro w site linked
    obtain ⟨pcW, r', m2⟩ := w
    obtain ⟨pc, top, kept'⟩ := site
    dsimp only at *
    subst pc
    have sixth (j : Nat) (mem : j ∈ saved) (ne8 : j ≠ 8) (ne27 : j ≠ 27) : r' j = r j := by
      rw [kept' j mem]
      have : ∀ j ∈ saved, j ≠ 1 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 15 := by decide
      simp [put_apply, this j mem, ne8, ne27]
    have block : r' 27 = r 10 := kept' 27 (by decide)
    have place : r' 8 = r 10 + word (len + 1) := kept' 8 (by decide)
    have span := X86.Counts.span d len
    obtain ⟨linked, ex⟩ := linked
    have f19 := (sixth 19 (by decide) (by decide) (by decide)).trans r19
    have f22 := (sixth 22 (by decide) (by decide) (by decide)).trans r22
    rv_steps 1 linked ex room' [f19, f22, X86.Counts.distance]
    refine ⟨_, .refl, _, rfl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, top,
      fun _ _ => rfl⟩, rfl, rfl, ?_⟩
    intro w site linked
    obtain ⟨pcW, r2, m3⟩ := w
    obtain ⟨pc, top2, kept2⟩ := site
    dsimp only at *
    subst pc
    have same (j : Nat) (mem : j ∈ saved) : r2 j = r' j := by
      rw [kept2 j mem]
      have : ∀ j ∈ saved, j ≠ 1 ∧ j ≠ 10 ∧ j ≠ 11 := by decide
      simp [put_apply, this j mem]
    have back (j : Nat) (mem : j ∈ saved) (ne8 : j ≠ 8) (ne27 : j ≠ 27) : r2 j = r j :=
      (same j mem).trans (sixth j mem ne8 ne27)
    refine numberInstall (d := d) linked room'
      ⟨top2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ small
      ((same 27 (by decide)).trans block) ((same 8 (by decide)).trans place)
    all_goals refine (back _ (by decide) (by decide) (by decide)).trans (by assumption)

/-- A byte of the magnitude and a full block. -/
theorem numberGrow (linked : WriterLinked p m) (room' : Room p 65776 1744 0 sp)
    (held : Regs (digitsLive g sp dst cell x d len len) r) (nine : r 9 = word rest)
    (max : r 24 = signedMax) (small : rest < 2 ^ 32) (limit : len ≤ 4) (null : len = 0 ↔ d = 0) :
    CheckedArrives p ⟨coreRV64ScriptNumBase + 150, r, m⟩ (fun t => ∃ q,
      Calling (sp + 18446744073709551472#64) q t.mem (HeapService.new).base
        (coreRV64ScriptNumBase + 192) t ∧ t.regs 10 = word (grown len) ∧ t.mem = m ∧
      GrowthCode p sp d len (UInt8.ofNat (rest % 256)) q
        (coreRV64ScriptNumBase + 192) (coreRV64ScriptNumBase + 278)
        (coreRV64ScriptNumBase + 292) (ByteAdded g sp dst cell x len (grown len) rest)) := by
  obtain ⟨linked, ex⟩ := linked
  obtain ⟨r2, r3, r4, r8, r18, r19, r20, r22, r23⟩ := digits_all held
  by_cases none : len = 0
  · subst none
    have huge : (0#64 == signedMax) = false := by decide
    rv_steps 4 linked ex room' [r2, r8, r19, r22, nine, max, BitVec.add_right_neg, bne,
      beq_self_eq_true, huge]
    refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      (by decide : (1#64 : Word) = word (grown 0)), rfl, numberAppend room' ?_ small limit null⟩
    simp [Regs, appendLive, put_apply, *]
    rfl
  · obtain ⟨twice, least, most, huge, zero⟩ := doubled (Nat.pos_of_ne_zero none) limit
    have size : grown len = 2 * len := by unfold grown; omega
    rv_steps 6 linked ex room' [r2, r8, r19, r22, nine, max, X86.Counts.distance, bne,
      beq_self_eq_true, huge, zero, twice, least, most]
    refine ⟨_, .refl, _, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl, r2, fun _ _ => rfl⟩,
      congrArg word size.symm, rfl, numberAppend room' ?_ small limit null⟩
    simp [Regs, appendLive, put_apply, *]

end BtcLean.Impl.ISA.RV64.CoreEval
