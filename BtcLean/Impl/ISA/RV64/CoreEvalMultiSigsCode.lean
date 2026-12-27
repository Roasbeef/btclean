import BtcLean.Impl.ISA.RV64.CoreEvalMultiKeysCode

/-!
  # The signature count of CHECKMULTISIG on RV64

  Checked claims:
  * A signature count outside of 0 to the key count fails with its own
    status.
  * For a valid count the code tests that all operands are there.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec out err alt altEnd : Word}
  {r : Nat → Word} {count : Nat}

/-- A signature count that is negative or above the key count ends the script. -/
theorem sigsBad {v : Word} {keys : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (errAt : r 19 = err) (value : readLE m (sp + 304#64) 8 = v)
    (keysAt : readLE m (sp + 120#64) 8 = word keys) (few : keys ≤ 20) (bad : keys < v.toNat)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 10410, r, m⟩ (fun t => ∃ heap,
      Changes (spots sp [(128#64, 8)]) m heap ∧
      FailedAt r altEnd alt (storeLE 4 heap err 8) t) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 10410 = Part.body.base + 22 by decide]
  have most : 18446744071562067968#64 ^^^ 18446744073709551615#64 = (2147483647#64 : Word) := by
    decide
  rv_steps 1 linked ex room [top, value, most]
  by_cases huge : (2147483647#64 : Word).toInt < v.toInt
  · simp only [huge, decide_true, ↓reduceIte]
    exact joinPath (exitCount (o := 14108) (c := 8) full room (by simp [put_apply]) (by exact top)
      (by exact errAt) out_ (by simp)) (by decide) fun t done => ⟨_, .refl, done⟩
  simp only [huge, decide_false, Bool.false_eq_true, ↓reduceIte]
  have built : Changes (spots sp [(128#64, 8)]) m
      (storeLE 8 m (sp + 128#64) (BitVec.signExtend 64 (BitVec.truncate 32 v))) := by slot_changes
  have now := full.changes built (List.forall_mem_singleton.mpr (room.own 128#64 8 (by decide)))
  rv_steps 1 linked ex room [top, value]
  by_cases minus : v.toInt < (0#64 : Word).toInt
  · rv_steps 1 linked ex room [top, minus]
    exact joinPath (exitCount (o := 14108) (c := 8) now room (by simp [put_apply]) (by exact top)
      (by exact errAt) (out_.changes built (by decide)) (by simp)) (by decide)
      fun t done => ⟨_, built, done⟩
  have same : BitVec.signExtend 64 (BitVec.truncate 32 v) = v := by
    have huge' : BitVec.slt 2147483647#64 v = false := by simpa [BitVec.slt] using huge
    have minus' : BitVec.slt v 0#64 = false := by simpa [BitVec.slt] using minus
    clear huge minus
    bv_decide
  have over : (word keys).toInt < v.toInt := by
    have plus : v.toInt = v.toNat := by
      rw [BitVec.toInt_eq_toNat_cond] at minus ⊢
      split at minus
      · rw [ite_eq_left ‹_›]
      · have := v.isLt
        exact absurd (show ((v.toNat : Int) - _ < _) by simp; omega) minus
    rw [word, word_int (by omega), plus]
    exact_mod_cast bad
  rv_steps 1 linked ex room [top, minus]
  rw [same] at linked built now ⊢
  rv_steps 1 linked ex room [top, keysAt, over]
  exact joinPath (exitCount (o := 14108) (c := 8) now room (by simp [put_apply]) (by exact top)
    (by exact errAt) (out_.changes built (by decide)) (by simp)) (by decide)
    fun t done => ⟨_, built, done⟩

/-- The slots that the tests of the signature count change. -/
def sigSlots : List (Word × Nat) := [(128#64, 8), (136#64, 8), (184#64, 4)]

/-- The size test of the stack with a valid signature count. -/
theorem sigsGood {keys sigs : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (errAt : r 19 = err) (inverse : r 20 = third)
    (value : readLE m (sp + 304#64) 8 = word sigs)
    (keysAt : readLE m (sp + 120#64) 8 = word keys) (few : keys ≤ 20) (good : sigs ≤ keys)
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count ≤ 8000512) (apart : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 10410, r, m⟩ (fun t => ∃ heap,
      Changes (spots sp sigSlots) m heap ∧
      if count < keys + 3 + sigs then FailedAt r altEnd alt (storeLE 4 heap err 17) t
      else (readLE heap (sp + 128#64) 8 = word sigs ∧
          readLE heap (sp + 136#64) 8 = word (keys + 3) ∧
          readLE heap (sp + 184#64) 4 = word (keys + 3 + sigs)) ∧
        CallSite sp (put r 26 (out + word (24 * count))) (evalEntry + 10482) t ∧
        t.regs 13 = out ∧ t.regs 14 = out ∧ t.regs 16 = word sigs ∧ t.mem = heap) := by
  have full := linked
  have ex := (linked_part linked .body).2
  replace linked := (linked_part linked .body).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 10410 = Part.body.base + 22 by decide]
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have v8 := apart.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65776) (65776 + 1744) vec 8 := by
    simpa using apart.field 0 8 (by decide)
  have most : 18446744071562067968#64 ^^^ 18446744073709551615#64 = (2147483647#64 : Word) := by
    decide
  have one : ((2147483647#64 : Word).toInt < (word sigs).toInt) = False := by
    rw [signedOver (n := sigs) (k := 2147483647) (by omega) (by decide)]
    exact eq_false (by omega)
  have two : ((word keys).toInt < (word sigs).toInt) = False := by
    rw [word, word, word_int (by omega), word_int (by omega)]
    exact eq_false (by omega)
  have low := X86.Counts.signed (n := sigs) (by omega)
  have plus := addSigned (n := keys) (k := 3) (by omega)
  have total := sumLow (n := keys + 3) (k := sigs) (by omega)
  have test : ((word (keys + 3 + sigs)).toInt ≤ (word count).toInt) =
      (keys + 3 + sigs ≤ count) := signedUpTo (by omega) (by omega)
  rv_steps 7 linked ex room [top, vecAt, value, keysAt, most, one, two, low,
    signedMinus (n := sigs) (by omega), first, last, inverse, plus, total,
    StackReads.foreign v8, StackReads.foreign v0, X86.Counts.distance,
    quotient (show count ≤ 10000000 by omega), X86.Counts.signed (n := count) (by omega), test,
    decide_eq_true_eq]
  have built : Changes (spots sp sigSlots) m (storeLE 4 (storeLE 8 (storeLE 8 m (sp + 128#64)
      (word sigs)) (sp + 136#64) (word (keys + 3))) (sp + 184#64) (word (keys + 3 + sigs))) := by
    slot_changes
  by_cases short : count < keys + 3 + sigs
  · simp only [short, Nat.not_le.mpr short, ↓reduceIte]
    rv_steps 1 linked ex room [top]
    have now := full.changes built (room.spots (by decide))
    exact joinPath (exitCount (o := 15264) (c := 17) now room (by simp [put_apply]) (by exact top)
      (by exact errAt) (out_.changes built (by decide)) (by simp)) (by decide)
      fun t done => ⟨_, built, done⟩
  simp only [short, Nat.not_lt.mp short, ↓reduceIte]
  refine ⟨_, .refl, _, built, ⟨by rv_norm [top], by rv_norm [top], ?_⟩, ⟨by dsimp only; decide, top,
    by simp [saved, put_apply]⟩, rfl, rfl, rfl, rfl⟩
  rv_norm [top, X86.Counts.low (show keys + 3 + sigs < 2 ^ 32 by omega)]

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
