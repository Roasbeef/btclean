import BtcLean.Impl.ISA.X86.InterpreterMultiCountCode

/-!
  # The key count of CHECKMULTISIG on x86-64

  Checked claims:
  * A key count outside of 0 to 20 fails with its own status.
  * A valid count is added to the opcode count. Then the code tests the
    limit of 201 opcodes and the size of the stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out err alt altEnd : Word}
  {r : Nat → Word} {f : Flags} {count : Nat}

/-- A key count that is negative or above 20 ends the script. -/
theorem keysBad {v : Word} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (value : readLE m (sp + 272#64) 8 = v)
    (bad : 20 < v.toNat)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 3591, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp [(44#64, 4)]) m heap ∧
      Fell fs sp (r 12) alt altEnd (storeLE 4 heap err 9) t) := by
  have full := linked
  have ex := (linked_part linked .count).2
  replace linked := (linked_part linked .count).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 3591 = Part.count.base + 89 by decide]
  have wide : (BitVec.zeroExtend 64 (BitVec.truncate 32 2147483648#64) : Word) = 2147483648#64 := by
    decide
  x86_steps 1 linked ex room [top, frame, value, wide]
  by_cases huge : (2147483648#64 + v) >>> 32 = 0#64
  · simp only [huge, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have over : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 v)).toNat < (20#64).toNat) ||
        BitVec.zeroExtend 64 (BitVec.truncate 32 v) == 20#64) = false := by
      have bad : 20#64 < v := bad
      rw [show decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 v)).toNat < (20#64).toNat) =
        decide (BitVec.zeroExtend 64 (BitVec.truncate 32 v) < 20#64) from rfl]
      bv_decide
    have bound : (BitVec.zeroExtend 64 (BitVec.truncate 32 20#64) : Word) = 20#64 := by decide
    have built : Changes (spots sp [(44#64, 4)]) m (storeLE 4 m (sp + 44#64) v) := by spot_changes
    have now := full.changes built (List.forall_mem_singleton.mpr (room.store 44#64 4 (by decide)))
    x86_steps 2 linked ex room [top, frame, bound, over, Bool.not_false, ↓reduceIte]
    exact joinPath (exitCount (o := 8199) (c := 9) now room (by exact top) (by exact frame)
      (out_.changes built (by decide)) (by simp)) (by decide) fun t done => ⟨_, built, done⟩
  · have some' : ((2147483648#64 + v) >>> 32 == 0#64) = false := by simpa using huge
    simp only [some', Bool.not_false, ↓reduceIte]
    exact joinPath (exitCount (o := 8199) (c := 9) full room (by exact top) (by exact frame) out_
      (by simp)) (by decide) fun t done => ⟨_, .refl, done⟩

/-- The slots that the tests of the key count change. -/
def keySlots : List (Word × Nat) := [(28#64, 4), (44#64, 4), (56#64, 8), (100#64, 4)]

/-- A valid key count is added to the opcode count. If there are enough
elements, the second number is read. -/
theorem keysGood {n keys : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (zero : r 3 = 0)
    (value : readLE m (sp + 272#64) 8 = word keys) (few : keys ≤ 20)
    (ops : readLE m (sp + 100#64) 4 = word n) (counted : n ≤ 201)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (small : count < 2 ^ 20) (apart : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24)
    (out_ : Exits p m sp err alt altEnd) :
    CheckedArrives p ⟨evalEntry + 3591, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp keySlots) m heap ∧ readLE heap (sp + 100#64) 4 = word (n + keys) ∧
      if 201 < n + keys then Fell fs sp (r 12) alt altEnd (storeLE 4 heap err 6) t
      else if count < keys + 2 then Fell fs sp (r 12) alt altEnd (storeLE 4 heap err 17) t
      else readLE heap (sp + 28#64) 4 = word (keys + 2) ∧
        readLE heap (sp + 44#64) 4 = word keys ∧
        Calling sp fs (put r 15 (word keys)) heap coreAMD64ReadNumberBase (evalEntry + 15871) t ∧
        t.regs 7 = sp + 280#64 ∧ t.regs 6 = out + word (24 * (count - (keys + 2))) ∧
        t.regs 2 = 0 ∧ t.regs 1 = 4) := by
  have full := linked
  have ex := (linked_part linked .count).2
  replace linked := (linked_part linked .count).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 3591 = Part.count.base + 89 by decide]
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have wide : (BitVec.zeroExtend 64 (BitVec.truncate 32 2147483648#64) : Word) = 2147483648#64 := by
    decide
  have range : (2147483648#64 + word keys) >>> 32 = 0#64 := by
    interval_cases keys <;> decide
  have low : BitVec.zeroExtend 64 (BitVec.truncate 32 (word keys)) = word keys :=
    Counts.low (by omega)
  have over : (decide ((word keys).toNat < (20#64).toNat) || word keys == 20#64) = true := by
    rw [Counts.value (by omega), Counts.upTo (by omega) (by decide)]
    simpa using few
  have sum : BitVec.zeroExtend 64 (BitVec.truncate 32 (word n + word keys)) = word (n + keys) := by
    rw [Counts.add]
    exact Counts.low (by omega)
  have bound : (BitVec.zeroExtend 64 (BitVec.truncate 32 20#64) : Word) = 20#64 := by decide
  x86_steps 3 linked ex room [top, frame, value, wide, range, low, bound, over, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  x86_norm [top, frame, ops]
  refine ⟨⟨room.load _ 4 (by decide), room.store _ 4 (by decide)⟩,
    (store_next linked ex (room.store _ 4 (by decide)) fun linked => ?_).2⟩
  have limit : (BitVec.zeroExtend 64 (BitVec.truncate 32 201#64) : Word) = 201#64 := by decide
  have signed := signedOver (n := n + keys) (k := 201) (by omega) (by decide)
  have again : BitVec.zeroExtend 64 (BitVec.truncate 32 (word (n + keys))) = word (n + keys) :=
    Counts.low (by omega)
  x86_steps 1 linked ex room [top, frame, sum, again, limit, signed]
  by_cases many : 201 < n + keys
  · simp only [many, decide_true, ↓reduceIte]
    have built : Changes (spots sp keySlots) m (storeLE 4 (storeLE 4 m (sp + 44#64) (word keys))
        (sp + 100#64) (word n + word keys)) := by spot_changes
    have now := full.changes built (room.spots (by decide))
    exact joinPath (exitCount (o := 17643) (c := 6) now room (by exact top) (by exact frame)
      (out_.changes built (by decide)) (by simp)) (by decide)
      fun t done => ⟨_, built, by rw [StackReads.four, sum], done⟩
  · simp only [many, decide_false, Bool.false_eq_true, ↓reduceIte]
    have v8 := apart.field 8 8 (by decide)
    have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
      simpa using apart.field 0 8 (by decide)
    have two : BitVec.zeroExtend 64 (BitVec.truncate 32 (word keys + 2#64)) = word (keys + 2) :=
      sumLow (by omega)
    have test := signedLess (n := keys + 2) (k := count) (by omega) (by omega)
    x86_steps 3 linked ex room [top, frame, vecAt, first, last, StackReads.foreign v8,
      StackReads.foreign v0, Counts.distance, quotient (show count < 2 ^ 32 by omega), two, test]
    have built : Changes (spots sp keySlots) m (storeLE 8 (storeLE 4 (storeLE 4 (storeLE 4 m
        (sp + 44#64) (word keys)) (sp + 100#64) (word n + word keys)) (sp + 28#64)
        (word (keys + 2))) (sp + 56#64) (out + word (24 * count))) := by spot_changes
    by_cases short : count < keys + 2
    · simp only [short, decide_true, ↓reduceIte]
      have now := full.changes built (room.spots (by decide))
      exact joinPath (exitCount (o := 17462) (c := 17) now room (by exact top) (by exact frame)
        (out_.changes built (by decide)) (by simp)) (by decide)
        fun t done => ⟨_, built, by x86_norm [sum], done⟩
    · simp only [short, decide_false, Bool.false_eq_true, ↓reduceIte]
      have back : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 4294967294#64) +
            -word keys)))) = -word (keys + 2) := by
        interval_cases keys <;> decide
      x86_steps 1 linked ex room [top, frame, back, fromEnd (Nat.not_lt.mp short),
        inRange (n := count) (k := keys + 2) (by omega) (by omega) (by omega), ↓reduceIte]
      refine enterPart .body 0 (full.changes built (room.spots (by decide))) (by decide)
        fun code exT => ?_
      simp only [Part.image] at code exT
      x86_steps 1 code exT room [top, frame, zero, headerOffset]
      refine ⟨by dsimp only; decide, _, .refl, _, built, by x86_norm [sum], ?_, ?_,
        ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, ?_⟩, rfl,
        rfl, rfl, rfl⟩
      · x86_norm [Counts.low (show keys + 2 < 2 ^ 32 by omega)]
      · x86_norm [low]
      · simp [calleeSaved, put_apply]

end BtcLean.Impl.ISA.X86.Interpreter.Multi
