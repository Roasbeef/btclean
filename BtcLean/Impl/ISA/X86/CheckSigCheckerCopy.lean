import BtcLean.Impl.ISA.X86.CheckSigCheckerEnter
import BtcLean.Impl.ISA.X86.CheckSigStorage

/-!
  # The signature copy of the x86-64 ECDSA checker

  The checker copies the signature into a new vector and removes the last
  byte, which is the hash type. An empty signature gives the answer zero.

  Checked claims:
  * The request has the size of the signature.
  * The last byte becomes the fifth argument of the digest function.
  * A negative amount is refused only for witness version zero.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vecSig ptr checker script version a stop : Word} {sig : List UInt8} {n : Nat}

/-- The callee-saved registers of the checker. The value in R12 changes. -/
def checking (sp checker version script slot : Word) : Nat → Word
  | 3 => checker
  | 5 => sp + 208#64
  | 12 => slot
  | 13 => version
  | 14 => script
  | _ => sp + 80#64

/-- The size of the signature is measured and requested. -/
theorem copyRequestSig (linked : Linked p m) (room : StackRoom p 61440 224 0 sp) (top : r 4 = sp)
    (bp : r 5 = sp + 208#64) (vec : r 12 = vecSig) (access : UserSpan p.readable vecSig 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecSig 16)
    (first : readLE m vecSig 8 = ptr) (last : readLE m (vecSig + 8#64) 8 = ptr + word sig.length)
    (small : sig.length ≤ 520) :
    CheckedArrives p ⟨checkRule + 167, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(8, 32)]) m heap ∧
      if sig = [] then t.pc = checkRule + 461 ∧ t.fsBase = fs ∧ t.regs 5 = sp + 208#64 ∧
        t.regs 0 = 0 ∧ t.mem = heap
      else Calling sp fs r heap (HeapService.new).base (checkRule + 229) t ∧
        t.regs 7 = word sig.length ∧ readLE t.mem (sp + 8#64) 8 = word sig.length) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have a8 : UserSpan p.readable (vecSig + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vecSig 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecSig 8 := fun i lt => gap i (by omega)
  have size : ptr + word sig.length - ptr = word sig.length := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  by_cases empty : sig = []
  · subst empty
    x86_steps 7 linked ex room [top, bp, vec, first, last, size, room.vector 16 (by decide),
      StackReads.foreign g8, StackReads.foreignTop g8, StackReads.foreign g0,
      StackReads.foreignTop g0, List.length_nil, word, BitVec.sub_self, beq_self_eq_true,
      ↓reduceIte] 461
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, rfl, rfl, by simp [put_apply, bp], rfl, rfl⟩
    spot_changes
  · x86_walk linked ex room [top, bp, vec, first, last, size, room.vector 16 (by decide),
      StackReads.foreign g8, StackReads.foreignTop g8, StackReads.foreign g0,
      StackReads.foreignTop g0] 461
    rw [Counts.differ ptr (List.length_pos_iff.mpr empty) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have plus : decide ((ptr + (word sig.length + -ptr)).toInt < 0) = false := by
      rw [BitVec.add_comm (word _), ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add,
        BitVec.toInt_eq_toNat_of_lt (by rw [Counts.value (by omega)]; omega)]
      exact decide_eq_false (by omega)
    x86_walk linked ex room [top, bp, plus, Bool.false_eq_true, ↓reduceIte]
    simp only [empty, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, ?_⟩
    · spot_changes
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · x86_norm [word]

/-- The new block holds the copy. The first two pointers address its start. -/
theorem copyPlace (linked : Linked p m) (room : StackRoom p 61440 224 0 sp) (top : r 4 = sp)
    (bp : r 5 = sp + 208#64) (vec : r 12 = vecSig) (access : UserSpan p.readable vecSig 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecSig 16)
    (first : readLE m vecSig 8 = ptr) (last : readLE m (vecSig + 8#64) 8 = ptr + word sig.length)
    (size : readLE m (sp + 8#64) 8 = word sig.length) (some : 0 < sig.length)
    (small : sig.length ≤ 520) (block : r 0 = a) (write : UserSpan p.writable a 1)
    (read : UserSpan p.readable ptr 1) :
    CheckedArrives p ⟨checkRule + 229, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(16, 24)]) m heap ∧ readLE heap (sp + 16#64) 8 = a ∧
      readLE heap (sp + 32#64) 8 = a + word sig.length ∧
      if sig.length = 1 then t.pc = checkRule + 299 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
        t.regs 12 = a + word sig.length ∧ t.regs 7 = a ∧
        (∀ j ∈ calleeSaved, j ≠ 12 → t.regs j = r j) ∧
        t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp fs (put r 12 (a + word sig.length)) heap (HeapService.move).base
          (checkRule + 296) t ∧
        t.regs 7 = a ∧ t.regs 6 = ptr ∧ t.regs 2 = word sig.length) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have a8 : UserSpan p.readable (vecSig + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vecSig 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecSig 8 := fun i lt => gap i (by omega)
  have count : ptr + word sig.length - ptr = word sig.length := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  x86_walk linked ex room [top, bp, vec, first, last, size, count, block,
    room.vector 16 (by decide), StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign g0, StackReads.foreignTop g0] 299
  have value := Counts.value (n := sig.length) (by omega)
  have signed : (word sig.length).toInt = sig.length := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]
  have cond : decide ((word sig.length).toInt ≤ (1#64 : Word).toInt) = decide (sig.length = 1) := by
    rw [signed]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  rw [cond]
  by_cases one : sig.length = 1
  · simp only [ite_eq_left one, decide_eq_true one, ↓reduceIte]
    x86_block linked 299
    have eq : (!(word sig.length == 1#64)) = false := by rw [one]; rfl
    simp only [eq, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 linked ex room [top] 299
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, ?_, ?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl⟩
    · spot_changes
    · x86_norm [word]
    · x86_norm [word]
      exact BitVec.add_comm _ _
    · simp [put_apply, top]
    · simp [calleeSaved, put_apply]
  · simp only [ite_eq_right one, decide_eq_false one, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top] 299
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, ?_, ?_, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩,
      rfl, rfl, rfl⟩
    · spot_changes
    · x86_norm [word]
    · x86_norm [word]
      exact BitVec.add_comm _ _
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]

/-- memmove returns the start of the copy. -/
theorem copyPlaced (linked : Linked p m) (block : r 0 = a) :
    CheckedArrives p ⟨checkRule + 296, r, f, m, fs⟩ (fun t => t.pc = checkRule + 299 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 7 = a ∧ ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 299
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, block, by simp [calleeSaved, put_apply]⟩

/-- The last byte leaves the vector. A negative amount is refused under
witness version zero only, and no amount is negative. -/
theorem copyType (linked : Linked p m) (room : StackRoom p 61440 224 0 sp)
    (bp : r 5 = sp + 208#64) (slot : r 12 = stop) (block : r 7 = a) (some : a ≠ stop)
    (read : UserSpan p.readable (stop - 1) 1)
    (away : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 (stop - 1) 1)
    (object : r 3 = checker) (amountRead : UserSpan p.readable (checker + 24#64) 8)
    (amountAway : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 (checker + 24#64) 8)
    (amount : (readLE m (checker + 24#64) 8).toNat < 2 ^ 63) :
    CheckedArrives p ⟨checkRule + 299, r, f, m, fs⟩ (fun t => t.pc = checkRule + 349 ∧
      t.fsBase = fs ∧ t.mem = storeLE 8 (storeLE 8 m (sp + 24#64) stop) (sp + 24#64) (stop - 1) ∧
      t.regs 8 = (m (stop - 1)).zeroExtend 64 ∧ t.regs 12 = stop - 1 ∧
      ∀ j ∈ 4 :: calleeSaved, j ≠ 12 → t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have differ : (a == stop) = false := by simpa using some
  have plus : decide ((readLE m (checker + 24#64) 8).toInt < 0) = false := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    exact decide_eq_false (by omega)
  have back : stop - 1 = stop + 18446744073709551615#64 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [back] at read away ⊢
  x86_steps 4 linked ex room [bp, slot, block, object, differ, plus, Bool.false_eq_true,
    StackReads.foreign amountAway, StackReads.foreign away, readByte, ↓reduceIte] 349
  have good : ∀ j ∈ 4 :: calleeSaved, j ≠ 12 → put (put r 8 ((m (stop +
      18446744073709551615#64)).zeroExtend 64)) 12 (stop + 18446744073709551615#64) j = r j := by
    simp [calleeSaved, put_apply]
  split
  · exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, good⟩
  · x86_steps 1 linked ex room [object, plus, Bool.false_eq_true,
      StackReads.foreign amountAway, ↓reduceIte] 349
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, good⟩

end BtcLean.Impl.ISA.X86.CheckSig
