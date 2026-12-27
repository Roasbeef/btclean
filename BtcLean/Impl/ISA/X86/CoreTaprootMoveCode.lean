import BtcLean.Impl.ISA.HeapScriptTake
import BtcLean.Impl.ISA.X86.CoreTaprootWeightCode
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode

/-!
  # The move of a tapscript and the call in x86-64 VerifyWitnessProgram

  Checked claims:
  * The copy moves into the script object.
  * The sum of the witness size starts with the prefix of the item count.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (prefixSize)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec src : Word} {n : Nat} {r : Nat → Word}
  {f : Flags}

/-- The two vectors and the size are the whole object. -/
private theorem objectMoved : ∃ done, Taken m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
    (storeLE 4 m (sp + 140#64) (((readLE m (sp + 332#64) 4).truncate 32).zeroExtend 64))
      (sp + 112#64) (readLE m (sp + 304#64) 8)) (sp + 120#64) (readLE m (sp + 312#64) 8))
        (sp + 124#64) (readLE m (sp + 316#64) 8)) (sp + 132#64) (readLE m (sp + 324#64) 8))
          (sp + 112#64) (sp + 304#64) 32 done ∧ ∀ j < 32, done j := by
  have step {mid : Memory} {done : Nat → Prop} (o w : Nat) (small : w ≤ 8) (fit : o + w ≤ 32)
      (h : Taken m mid (sp + 112#64) (sp + 304#64) 32 done) := h.move small fit (by decide)
  have c1 := step (mid := m) 28 4 (by decide) (by decide) .start
  have c2 := step 0 8 (by decide) (by decide) c1
  have c3 := step 8 8 (by decide) (by decide) c2
  have c4 := step 12 8 (by decide) (by decide) c3
  have c5 := step 20 8 (by decide) (by decide) c4
  have every : ∀ j < 32, ((((False ∨ 28 ≤ j ∧ j < 28 + 4) ∨ 0 ≤ j ∧ j < 0 + 8) ∨
      8 ≤ j ∧ j < 8 + 8) ∨ 12 ≤ j ∧ j < 12 + 8) ∨ 20 ≤ j ∧ j < 20 + 8 := fun j lt => by omega
  have found : ∃ done, Taken m _ (sp + 112#64) (sp + 304#64) 32 done ∧ ∀ j < 32, done j :=
    ⟨_, c5, every⟩
  simp only [word, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at found ⊢
  have half : ((readLE m (sp + 332#64) 4).truncate 32).zeroExtend 64 = readLE m (sp + 332#64) 4 :=
    readLE_half ..
  rw [half]
  exact found

/-- The copy moves into the script object, and the loop over the `n` items
starts. -/
theorem moveStart (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (witness : r 3 = vec) (inline : readLE m (sp + 140#64) 4 = 0)
    (read : UserSpan p.readable vec 16) (first : readLE m vec 8 = src)
    (last : readLE m (vec + 8#64) 8 = src + word (24 * n)) (few : n ≤ 4000000) :
    CheckedArrives p ⟨programEntry + 2446, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 2602 ∧ t.fsBase = fs ∧ t.regs 1 = src ∧
      t.regs 7 = src + word (24 * n) ∧ t.regs 0 = word (prefixSize n) ∧
      t.regs 10 = 4294967295#64 ∧ (∀ j ∈ [3, 4, 5, 12, 13, 14, 15], t.regs j = r j) ∧
      Changes (spots sp [(112#64, 32)]) m t.mem ∧
      ∃ done, Taken m t.mem (sp + 112#64) (sp + 304#64) 32 done ∧ ∀ j < 32, done j) := by
  have whole := linked
  have ex := (runPiece linked .move).2
  replace linked := (runPiece linked .move).1
  simp only [RunPiece.image] at linked ex
  rw [show programEntry + 2446 = RunPiece.move.base + 0 by decide]
  have low := read.head 8 (by decide)
  have high := read.at_ 8 8 (by decide)
  have even : (sp + 304#64).toNat % 16 = 0 := room.vector 304 (by decide)
  have even' : (sp + 112#64).toNat % 16 = 0 := room.vector 112 (by decide)
  have fits : (!(decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 28#64)).toNat) ||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ==
          BitVec.zeroExtend 64 (BitVec.truncate 32 28#64))) = false := by decide
  x86_steps 1 linked ex room [frame, inline, fits, Bool.false_eq_true, ↓reduceIte]
  x86_steps 1 linked ex room [frame, witness, first, last] 26
  refine ⟨high, low, ?_⟩
  x86_aligned linked 26
  x86_norm [frame]
  refine ⟨⟨even, by stack_access room⟩, even, by stack_access room, ?_⟩
  refine enterRun .move 40 (whole.slots (os := [(140#64, 4)]) room (by spot_changes) (by decide))
    (by decide) fun linked ex => ?_
  simp only [RunPiece.image] at linked ex
  x86_steps 1 linked ex room [frame, Counts.distance] 54
  x86_steps 1 linked ex room [frame, even', ↓reduceIte] 61
  refine ⟨trivial, ?_⟩
  refine enterRun .move 61 (whole.slots (os := [(112#64, 16), (140#64, 4)]) room
    (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
  simp only [RunPiece.image] at linked ex
  have value : (word (24 * n)).toNat = 24 * n := Counts.value (by omega)
  have below : (decide (24 * n < (6048#64 : Word).toNat) || word (24 * n) == 6048#64) =
      decide (n ≤ 252) := by
    rw [show (6048#64 : Word) = word 6048 from rfl, Counts.same (by omega) (by decide),
      Counts.value (by decide), Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have below' : (decide (24 * n < (1572840#64 : Word).toNat) || word (24 * n) == 1572840#64) =
      decide (n ≤ 65535) := by
    rw [show (1572840#64 : Word) = word 1572840 from rfl, Counts.same (by omega) (by decide),
      Counts.value (by decide), Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  obtain ⟨done, taken, every⟩ := objectMoved (m := m) (sp := sp)
  by_cases one : n ≤ 252
  · x86_steps 2 linked ex room [frame, value, below, one, decide_true, ↓reduceIte]
    refine enterRun .call 82 (whole.slots (os := [(112#64, 32)]) room
      (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 1 linked ex room [frame]
    refine enterRun .weight 0 (whole.slots (os := [(112#64, 32)]) room
      (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 1 linked ex room [frame]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      by simp [prefixSize, one, put_apply, word], by simp [put_apply], by simp [put_apply],
      by spot_changes, done, taken, every⟩
  by_cases three : n ≤ 65535
  · x86_steps 3 linked ex room [frame, value, below, below', one, three, decide_false,
      decide_true, Bool.false_eq_true, ↓reduceIte]
    refine enterRun .call 72 (whole.slots (os := [(112#64, 32)]) room
      (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 1 linked ex room [frame]
    refine enterRun .weight 0 (whole.slots (os := [(112#64, 32)]) room
      (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 1 linked ex room [frame]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      by simp [prefixSize, one, three, put_apply, word], by simp [put_apply],
      by simp [put_apply], by spot_changes, done, taken, every⟩
  · have under : decide ((103079215080#64 : Word).toNat < 24 * n) = false :=
      decide_eq_false (by
        rw [show (103079215080#64 : Word).toNat = 103079215080 by decide]
        omega)
    x86_steps 4 linked ex room [frame, value, below, below', one, three, under, decide_false,
      Bool.false_eq_true, ↓reduceIte] 113
    refine enterRun .weight 0 (whole.slots (os := [(112#64, 32)]) room
      (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
    simp only [RunPiece.image] at linked ex
    x86_steps 1 linked ex room [frame]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      by simp [prefixSize, one, three, put_apply, word], by simp [put_apply],
      by simp [put_apply], by spot_changes, done, taken, every⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
