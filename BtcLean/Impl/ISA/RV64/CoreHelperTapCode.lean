import BtcLean.Impl.ISA.RV64.CoreHelperEnter
import BtcLean.Impl.ISA.RV64.CoreHelperLeave

/-!
  # The tapscript branch of Core's EvalChecksig on RV64

  For signature version 3 EvalChecksig runs the inlined tapscript check. It
  stores whether the signature is empty, charges 50 from the budget in the
  execution data for a signature that is not, rejects an empty key and
  tail-calls the Schnorr method of the checker for a key of 32 bytes. Keys
  of other sizes pass, because the policy flag against them is not a
  consensus flag.

  Checked claims:
  * `tapEnter`, `tapEmpty`, `tapCharge`, `tapKey` and `tapTail`: the machine
    steps of the branch, up to the epilogue at offset 440 or to the tail
    call.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots StackReads.foreign StackReads.foreignTop)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {E : HelperCall}
  {guard exec sigFirst keyFirst w table target : Word} {n kn : Nat}

/-- The registers that the tapscript branch keeps: the frame, the version,
the flags, the execution data, the operands, the guard, the two result
places and the checker. -/
def tapLive (E : HelperCall) (exec : Word) : List (Nat × Word) :=
  [(2, E.sp), (3, E.g 3), (4, E.g 4), (8, 3#64), (9, X86.Eval.Consensus.argument E.flags),
    (14, exec), (16, E.checker), (18, E.sig), (19, E.key), (20, E.cell), (21, E.err),
    (22, E.out), (23, E.checker)]

/-- The registers hold the values of the tapscript branch. -/
def TapHold (E : HelperCall) (exec : Word) (r : Nat → Word) : Prop :=
  ∀ v ∈ tapLive E exec, r v.1 = v.2

/-- The fields of `TapHold`. -/
theorem TapHold.all (h : TapHold E exec r) :
    r 2 = E.sp ∧ r 3 = E.g 3 ∧ r 4 = E.g 4 ∧ r 8 = 3#64 ∧
      r 9 = X86.Eval.Consensus.argument E.flags ∧ r 14 = exec ∧ r 16 = E.checker ∧
      r 18 = E.sig ∧ r 19 = E.key ∧ r 20 = E.cell ∧ r 21 = E.err ∧ r 22 = E.out ∧
      r 23 = E.checker := by
  simpa only [TapHold, tapLive, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] using h

/-- The byte that tells whether the signature is empty. -/
private theorem empty_byte (small : n < 2 ^ 30) :
    (if 0 < (sigFirst + -(sigFirst + word n)).toNat then 1#64 else 0#64) =
      if n = 0 then 0#64 else 1#64 := by
  have value : (word n).toNat = n := X86.Counts.value (by omega)
  rw [show sigFirst + -(sigFirst + word n) = -word n by bv_omega]
  by_cases zero : n = 0
  · subst zero; rfl
  · have pos : 0 < (-word n).toNat := by
      rw [BitVec.toNat_neg, value, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [pos, zero, ↓reduceIte]

/-- The test for an empty signature. -/
private theorem empty_test (small : n < 2 ^ 30) :
    (sigFirst == sigFirst + word n) = decide (n = 0) := by
  have value : (word n).toNat = n := X86.Counts.value (by omega)
  by_cases zero : n = 0
  · subst zero; simp [word]
  · simp only [zero, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro same
    have := congrArg BitVec.toNat (show word n = 0#64 by bv_omega)
    rw [value] at this
    exact zero this

/-- The table entry of the stack guard, relative to the function. -/
private theorem tapGuard : coreRV64EvalCheckSigBase + 7061336#64 = guardSlot := by
  decide

/-- From the entry of EvalChecksig with signature version 3 to the test for
an empty signature. The helper has stored whether the signature is empty. -/
theorem tapEnter (linked : Linked p m) (room : Room p 65536 240 0 E.sp)
    (top : r 2 = E.sp + 240#64) (kept : ∀ j ∈ saved, r j = E.g j) (link : r 1 = E.back)
    (seen : GuardSeen p m (E.sp - BitVec.ofNat 64 65536) (65536 + 240) E.cell guard)
    (sig : r 10 = E.sig) (key : r 11 = E.key) (execArg : r 14 = exec)
    (flags : r 15 = X86.Eval.Consensus.argument E.flags) (checker : r 16 = E.checker)
    (kind : r 17 = 3#64)
    (errArg : readLE m (E.sp + 240#64) 8 = E.err)
    (errRead : DataAccess p.readable (E.sp + 240#64) 8)
    (outArg : readLE m (E.sp + 248#64) 8 = E.out)
    (outRead : DataAccess p.readable (E.sp + 248#64) 8)
    (read1 : DataAccess p.readable E.sig 8) (read2 : DataAccess p.readable (E.sig + 8#64) 8)
    (gap1 : DisjointRead (E.sp - BitVec.ofNat 64 65536) (65536 + 240) E.sig 8)
    (gap2 : DisjointRead (E.sp - BitVec.ofNat 64 65536) (65536 + 240) (E.sig + 8#64) 8)
    (first : readLE m E.sig 8 = sigFirst)
    (last : readLE m (E.sig + 8#64) 8 = sigFirst + word n) (small : n < 2 ^ 30)
    (outWrite : DataAccess p.writable E.out 1) :
    CheckedArrives p ⟨helperEntry + 0, r, m⟩ (fun t => ∃ m',
      Changes (spots E.sp [(120, 120)]) m m' ∧
      Slots m' E.sp (helperSaved E.g guard E.back) ∧
      t.mem = storeLE 1 m' E.out (if n = 0 then 0#64 else 1#64) ∧
      t.pc = (if n = 0 then helperEntry + 236 else helperEntry + 130) ∧
      t.regs 11 = sigFirst ∧ t.regs 12 = sigFirst + word n ∧ TapHold E exec t.regs) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  have s1 := seen.slotRead
  have s2 := seen.read
  rv_steps 14 linked ex room [top, sig, key, execArg, flags, checker, kind, errArg, outArg,
    tapGuard, seen.slot, seen.value, link, StackReads.foreign seen.slotGap,
      StackReads.foreign seen.gap]
  rv_steps 4 linked ex room [top, sig, key, execArg, flags, checker, kind, errArg, outArg,
    StackReads.foreign gap1, StackReads.foreign gap2, first, last]
  rw [empty_byte small, empty_test small]
  refine ⟨_, .refl, _, ?_, ?_, rfl, ?_, rfl, rfl, ?_⟩
  · repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine X86.StackReads.spot ?_ _ (by decide)
  · simp only [Slots, helperSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept]
  · by_cases zero : n = 0 <;> simp [zero]
  · simp only [TapHold, tapLive, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    simp [put_apply, kept, execArg, checker]

/-- The test for an empty key. -/
private theorem same_test (a : Word) (small : kn < 2 ^ 30) :
    (a + word kn == a) = decide (kn = 0) := by
  have value : (word kn).toNat = kn := X86.Counts.value (by omega)
  by_cases zero : kn = 0
  · subst zero; simp [word]
  · simp only [zero, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro same
    have := congrArg BitVec.toNat (show word kn = 0#64 by bv_omega)
    rw [value] at this
    exact zero this

/-- The test for a key of 32 bytes. -/
private theorem wide_test (a : Word) (small : kn < 2 ^ 30) :
    (a + (word kn + 18446744073709551584#64) == a) = decide (kn = 32) := by
  have value : (word kn).toNat = kn := X86.Counts.value (by omega)
  by_cases wide : kn = 32
  · subst wide
    simp only [decide_true, beq_iff_eq]
    rw [show word 32 + 18446744073709551584#64 = 0#64 by decide, BitVec.add_zero]
  · simp only [wide, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro same
    have := congrArg BitVec.toNat (show word kn = 32#64 by bv_omega)
    rw [value] at this
    exact wide this

/-- The same test, negated. -/
private theorem wide_ne (a : Word) (small : kn < 2 ^ 30) :
    (a + (word kn + 18446744073709551584#64) != a) = !decide (kn = 32) := by
  rw [← wide_test a small]
  rfl

/-- The policy rule against unknown key types is off in a consensus flag
word. -/
private theorem keyPolicy (flags : Script.Flags) :
    X86.Eval.Consensus.argument flags >>> 20 &&& 1#64 = 0#64 := by
  cases flags
  decide +revert +kernel

/-- With an empty signature only an empty key fails. -/
theorem tapEmpty (linked : Linked p m) (hold : TapHold E exec r)
    (read1 : DataAccess p.readable E.key 8) (read2 : DataAccess p.readable (E.key + 8#64) 8)
    (first : readLE m E.key 8 = keyFirst)
    (last : readLE m (E.key + 8#64) 8 = keyFirst + word kn) (small : kn < 2 ^ 30)
    (nonzero : E.err ≠ 0) (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨helperEntry + 236, r, m⟩ (fun t => t.pc = helperEntry + 440 ∧
      (∀ j ∈ [2, 3, 4, 20], t.regs j = r j) ∧
      t.regs 8 = (if kn = 0 then 0#64 else 1#64) ∧
      t.mem = if kn = 0 then storeLE 4 m E.err 28 else m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, r9, r14, r16, r18, r19, r20, r21, r22, r23⟩ := hold.all
  rv_block linked
  rv_norm [r19, first, last, same_test keyFirst small]
  refine ⟨read2, read1, ?_⟩
  by_cases zero : kn = 0
  · simp only [zero, decide_true, ↓reduceIte]
    rv_block linked
    rv_norm [r21, nonzero, show (E.err == 0#64) = false from beq_false_of_ne nonzero]
    rv_block linked
    rv_norm [r21]
    refine store_next linked ex write fun linked => ?_
    rv_block linked 440
    exact ⟨_, .refl, rfl, by simp [put_apply], rfl, rfl⟩
  · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_block linked
    rv_norm [r9, keyPolicy, wide_test keyFirst small]
    by_cases wide : kn = 32
    · simp only [wide, decide_true, ↓reduceIte]
      rv_block linked 440
      exact ⟨_, .refl, rfl, by simp [put_apply], rfl, rfl⟩
    · simp only [wide, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_block linked
      rv_norm [r9, keyPolicy, show (0#64 == 0#64) = true from rfl]
      rv_block linked 440
      exact ⟨_, .refl, rfl, by simp [put_apply], rfl, rfl⟩

/-- A signature costs 50 from the budget. When the budget falls below zero
the check fails. -/
theorem tapCharge (linked : Linked p m) (hold : TapHold E exec r)
    (initRead : DataAccess p.readable (exec + 74#64) 1) (init : readLE m (exec + 74#64) 1 ≠ 0)
    (budgetRead : DataAccess p.readable (exec + 80#64) 8)
    (budgetWrite : DataAccess p.writable (exec + 80#64) 8)
    (budget : readLE m (exec + 80#64) 8 = w)
    (nonzero : E.err ≠ 0) (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨helperEntry + 130, r, m⟩ (fun t =>
      (∀ j ∈ [2, 3, 4, 20], t.regs j = r j) ∧
      if (w - 50#64).toInt < 0 then t.pc = helperEntry + 440 ∧ t.regs 8 = 0#64 ∧
        t.mem = storeLE 4 (storeLE 8 m (exec + 80#64) (w - 50#64)) E.err 48
      else t.pc = helperEntry + 150 ∧ t.mem = storeLE 8 m (exec + 80#64) (w - 50#64) ∧
        TapHold E exec t.regs ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, r9, r14, r16, r18, r19, r20, r21, r22, r23⟩ := hold.all
  rv_block linked
  rv_norm [r14, show (readLE m (exec + 74#64) 1 == 0#64) = false from beq_false_of_ne init]
  refine ⟨initRead, ?_⟩
  rv_block linked
  rv_norm [r14, budget]
  refine ⟨budgetRead, store_next linked ex budgetWrite fun linked => ?_⟩
  rv_block linked
  rv_norm [r14]
  simp only [show (0#64 : Word).toInt = 0 from rfl]
  by_cases low : (w + 18446744073709551566#64).toInt < 0
  · simp only [low, decide_true, ↓reduceIte]
    rv_block linked
    rv_norm [r21, show (E.err == 0#64) = false from beq_false_of_ne nonzero]
    rv_block linked
    rv_norm [r21]
    refine store_next linked ex write fun linked => ?_
    rv_block linked 440
    exact ⟨_, .refl, by simp [put_apply], rfl, rfl, rfl⟩
  · simp only [low, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, .refl, by simp [put_apply], rfl, rfl, fun v mem => ?_, rfl, rfl⟩
    have := hold v mem
    simp only [tapLive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [put_apply] using this

/-- After the charge an empty key fails, a key of 32 bytes goes on to the
Schnorr check and any other key passes. -/
theorem tapKey (linked : Linked p m) (hold : TapHold E exec r)
    (read1 : DataAccess p.readable E.key 8) (read2 : DataAccess p.readable (E.key + 8#64) 8)
    (first : readLE m E.key 8 = keyFirst)
    (last : readLE m (E.key + 8#64) 8 = keyFirst + word kn) (small : kn < 2 ^ 30)
    (nonzero : E.err ≠ 0) (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨helperEntry + 150, r, m⟩ (fun t =>
      (∀ j ∈ [2, 3, 4, 20], t.regs j = r j) ∧
      if kn = 32 then t.pc = helperEntry + 168 ∧ t.mem = m ∧ t.regs 13 = keyFirst ∧
        TapHold E exec t.regs ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12
      else t.pc = helperEntry + 440 ∧ t.regs 8 = (if kn = 0 then 0#64 else 1#64) ∧
        t.mem = if kn = 0 then storeLE 4 m E.err 28 else m) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, r9, r14, r16, r18, r19, r20, r21, r22, r23⟩ := hold.all
  rv_block linked
  rv_norm [r19, first, last, same_test keyFirst small]
  refine ⟨read2, read1, ?_⟩
  by_cases zero : kn = 0
  · simp only [zero, decide_true, ↓reduceIte, show (0 : Nat) ≠ 32 by decide]
    rv_block linked
    rv_norm [r21, nonzero, show (E.err == 0#64) = false from beq_false_of_ne nonzero]
    rv_block linked
    rv_norm [r21]
    refine store_next linked ex write fun linked => ?_
    rv_block linked 440
    exact ⟨_, .refl, by simp [put_apply], rfl, rfl, rfl⟩
  · simp only [zero, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_block linked
    rv_norm [wide_ne keyFirst small]
    by_cases wide : kn = 32
    · simp only [wide, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, .refl, by simp [put_apply], rfl, rfl, by simp [put_apply], fun v mem => ?_,
        by simp [put_apply], by simp [put_apply]⟩
      have := hold v mem
      simp only [tapLive, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> simpa [put_apply] using this
    · simp only [wide, decide_false, Bool.not_false, ↓reduceIte]
      rv_block linked
      rv_norm [r9, keyPolicy, show (0#64 == 0#64) = true from rfl]
      rv_block linked 440
      exact ⟨_, .refl, by simp [put_apply], rfl, rfl, rfl⟩

/-- The Schnorr check of the checker is a tail call. It returns to the
caller of EvalChecksig with the caller's registers. -/
theorem tapTail (linked : Linked p m) (room : Room p 65536 240 0 E.sp) (hold : TapHold E exec r)
    (gp : r 3 = E.g 3) (tp : r 4 = E.g 4)
    (tls : DataAccess p.readable E.cell 8) (canary : readLE m E.cell 8 = guard)
    (saves : Slots m E.sp (helperSaved E.g guard E.back))
    (objectRead : DataAccess p.readable E.checker 8) (object : readLE m E.checker 8 = table)
    (entryRead : DataAccess p.readable (table + 8#64) 8)
    (entry : readLE m (table + 8#64) 8 = target) (even : target.toNat % 2 = 0) :
    CheckedArrives p ⟨helperEntry + 168, r, m⟩ (fun t =>
      CallSite (E.sp + 240#64) E.g target t ∧ t.regs 1 = E.back ∧ t.mem = m ∧
      t.regs 10 = E.checker ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 - r 11 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = 32 ∧ t.regs 15 = 3 ∧ t.regs 16 = exec ∧ t.regs 17 = E.err) := by
  have ex := (linked .helper).2
  replace linked := (linked .helper).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨top, -, -, r8, r9, r14, r16, r18, r19, r20, r21, r22, r23⟩ := hold.all
  simp only [Slots, helperSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saves
  obtain ⟨s120, s136, s144, s152, s160, s168, s176, s184, s192, s200, s208, s216, s224, s232, -⟩ :=
    saves
  rv_steps 2 linked ex room [top, r16, r20, r14, r21, r23, object, entry, s120, canary, s136,
    s144, s152, s160, s168, s176, s184, s192, s200, s208, s216, s224, s232]
  refine ⟨_, .refl, ⟨even_link even, by simp [put_apply], by simp [saved, put_apply, gp, tp]⟩,
    by simp [put_apply], rfl, by simp [put_apply], by simp [put_apply], ?_, by simp [put_apply],
    by simp [put_apply], by simp [put_apply], by simp [put_apply], by simp [put_apply]⟩
  simp [put_apply]

end BtcLean.Impl.ISA.RV64.CoreSpend
