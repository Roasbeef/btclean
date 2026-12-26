import BtcLean.Impl.ISA.RV64.CoreEvalMultiCountCode

/-!
  # The key count of CHECKMULTISIG on RV64

  Checked claims:
  * A key count outside of 0 to 20 fails with its own status.
  * A valid count is added to the opcode count. Then the code tests the
    limit of 201 opcodes and the size of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.eight)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {sp vec out err alt altEnd : Word}
  {r : Nat → Word} {count : Nat}

/-- A key count that is negative or above 20 ends the script. -/
theorem keysBad {v : Word} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (errAt : r 19 = err) (value : readLE m (sp + 296#64) 8 = v)
    (bad : 20 < v.toNat) (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 2114, r, m⟩ (fun t => ∃ heap,
      Changes (spots sp [(120#64, 8)]) m heap ∧
      FailedAt r altEnd alt (storeLE 4 heap err 9) t) := by
  have full := linked
  have ex := (linked_part linked .count).2
  replace linked := (linked_part linked .count).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 2114 = Part.count.base + 54 by decide]
  have ones : (18446744073709551615#64 : Word) >>> 32 = 4294967295#64 := by decide
  have high : (1#64 : Word) <<< 31 = 2147483648#64 := by decide
  rv_steps 1 linked ex room [top, value, ones, high]
  by_cases huge : (2147483648#64 + v).toNat ≤ 4294967295
  · simp only [huge, decide_true, ↓reduceIte]
    have over : ¬(BitVec.signExtend 64 (BitVec.truncate 32 v)).toNat ≤ 20 := by
      have bad : 20#64 < v := bad
      have huge : 2147483648#64 + v ≤ 4294967295#64 := huge
      have goal : ¬BitVec.signExtend 64 (BitVec.truncate 32 v) ≤ 20#64 := by bv_decide
      exact goal
    rv_steps 3 linked ex room [top, value, over]
    have built : Changes (spots sp [(120#64, 8)]) m
        (storeLE 8 m (sp + 120#64) (BitVec.signExtend 64 (BitVec.truncate 32 v))) := by slot_changes
    have now := full.changes built (List.forall_mem_singleton.mpr (room.own 120#64 8 (by decide)))
    exact joinPath (exitCount (o := 11102) (c := 9) now room (by simp [put_apply]) (by exact top)
      (by exact errAt) (out_.changes built (by decide)) (by simp)) (by decide)
      fun t done => ⟨_, built, done⟩
  · simp only [huge, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_steps 1 linked ex room [top]
    exact joinPath (exitCount (o := 11102) (c := 9) full room (by simp [put_apply]) (by exact top)
      (by exact errAt) out_ (by simp)) (by decide) fun t done => ⟨_, .refl, done⟩

/-- The slots that the tests of the key count change. -/
def keySlots : List (Word × Nat) := [(72#64, 8), (120#64, 8), (168#64, 8)]

/-- A valid key count is added to the opcode count. If there are enough
elements, the second number is read. -/
theorem keysGood {n keys : Nat} (linked : Linked p m) (room : Room p 65776 1744 0 sp)
    (top : r 2 = sp) (vecAt : r 9 = vec) (errAt : r 19 = err) (inverse : r 20 = third)
    (value : readLE m (sp + 296#64) 8 = word keys) (few : keys ≤ 20)
    (ops : readLE m (sp + 72#64) 8 = word n) (counted : n ≤ 201)
    (read : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count ≤ 8000512) (apart : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 24)
    (minimal : readLE m (sp + 104#64) 8 = 0)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 2114, r, m⟩ (fun t => ∃ heap,
      Changes (spots sp keySlots) m heap ∧ readLE heap (sp + 72#64) 8 = word (n + keys) ∧
      if 201 < n + keys then FailedAt r altEnd alt (storeLE 4 heap err 6) t
      else if count < keys + 2 then FailedAt r altEnd alt (storeLE 4 heap err 17) t
      else readLE heap (sp + 168#64) 8 = word (keys + 2) ∧
        readLE heap (sp + 120#64) 8 = word keys ∧
        Calling sp r heap coreRV64ReadNumberBase (evalEntry + 10410) t ∧
        t.regs 10 = sp + 304#64 ∧ t.regs 11 = out + word (24 * (count - (keys + 2))) ∧
        t.regs 12 = 0 ∧ t.regs 13 = 4) := by
  have full := linked
  have ex := (linked_part linked .count).2
  replace linked := (linked_part linked .count).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 2114 = Part.count.base + 54 by decide]
  have ones : (18446744073709551615#64 : Word) >>> 32 = 4294967295#64 := by decide
  have high : (1#64 : Word) <<< 31 = 2147483648#64 := by decide
  have r8 := field_access read even 8#64 8 (by decide) (by decide)
  have r0 := first_access read even 8 (by decide) (by decide)
  have v8 := apart.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65776) (65776 + 1744) vec 8 := by
    simpa using apart.field 0 8 (by decide)
  have range : (2147483648#64 + word keys).toNat ≤ 4294967295 := by
    interval_cases keys <;> decide
  have low := X86.Counts.signed (n := keys) (by omega)
  have value' := X86.Counts.value (n := keys) (by omega)
  have sum : BitVec.signExtend 64 (BitVec.truncate 32 (word keys + word n)) = word (n + keys) := by
    rw [BitVec.add_comm]
    exact sumLow (by omega)
  have limit := signedUpTo (n := n + keys) (k := 201) (by omega) (by decide)
  rv_steps 5 linked ex room [top, value, ones, high, range, low, value', few, ops, sum,
    limit, decide_eq_true_eq]
  by_cases many : 201 < n + keys
  · simp only [many, Nat.not_le.mpr many, ↓reduceIte]
    rv_steps 1 linked ex room [top]
    have built : Changes (spots sp keySlots) m (storeLE 8 (storeLE 8 m (sp + 120#64) (word keys))
        (sp + 72#64) (word (n + keys))) := by slot_changes
    have now := full.changes built (room.spots (by decide))
    exact joinPath (exitCount (o := 15754) (c := 6) now room (by simp [put_apply]) (by exact top)
      (by exact errAt) (out_.changes built (by decide)) (by simp)) (by decide)
      fun t done => ⟨_, built, StackReads.eight _ _ _, done⟩
  simp only [many, Nat.not_lt.mp many, ↓reduceIte]
  have two := addSigned (n := keys) (k := 2) (by omega)
  have test : ((word (keys + 2)).toInt ≤ (word count).toInt) = (keys + 2 ≤ count) :=
    signedUpTo (by omega) (by omega)
  rv_steps 2 linked ex room [top, vecAt, first, last, StackReads.foreign v8, StackReads.foreign v0,
    X86.Counts.distance, inverse, quotient (show count ≤ 10000000 by omega), two,
    X86.Counts.signed (n := count) (by omega), test, decide_eq_true_eq]
  have built : Changes (spots sp keySlots) m (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 120#64)
      (word keys)) (sp + 72#64) (word (n + keys))) (sp + 168#64) (word (keys + 2))) := by
    slot_changes
  by_cases short : count < keys + 2
  · simp only [short, Nat.not_le.mpr short, ↓reduceIte]
    rv_steps 1 linked ex room [top]
    have now := full.changes built (room.spots (by decide))
    exact joinPath (exitCount (o := 15774) (c := 17) now room (by simp [put_apply]) (by exact top)
      (by exact errAt) (out_.changes built (by decide)) (by simp)) (by decide)
      fun t done => ⟨_, built, by rv_norm [top], done⟩
  simp only [short, Nat.not_lt.mp short, ↓reduceIte]
  have back : BitVec.signExtend 64 (BitVec.truncate 32 (18446744073709551614#64 + -word keys)) =
      -word (keys + 2) := by
    interval_cases keys <;> decide
  rv_steps 2 linked ex room [top, back, fromEnd (Nat.not_lt.mp short),
    Nat.not_le.mpr (inRange (n := count) (k := keys + 2) (by omega) (by omega) (by omega))]
  refine enterPart .body 0 (full.changes built (room.spots (by decide))) (by decide)
    fun code exT => ?_
  simp only [Part.image] at code exT
  rv_steps 1 code exT room [top, headerOffset, minimal]
  exact ⟨_, .refl, _, built, by rv_norm [top], by rv_norm [top], by rv_norm [top],
    ⟨by dsimp only; decide, rfl, show Part.body.base + 22#64 = _ by decide, top,
      by simp [saved, put_apply]⟩, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.CoreEval.Multi
