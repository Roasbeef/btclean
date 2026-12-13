import BtcLean.Impl.ISA.RV64.NumberEntry
import BtcLean.Impl.ISA.Core.Install
import BtcLean.Script.Num

/-!
  # The serialized byte for OP_1 through OP_16

  After the allocation the serializer stores one byte, records its
  bounds in a local vector, tests its sign and copies the three
  pointers into the caller's vector.

  Checked claims:
  * The positive numbers through 16 fit in one byte without a sign suffix.
  * The result has the bytes of ScriptNum.encode and capacity one.
  * Writes touch only the byte, the local vector and the output header.
-/

namespace BtcLean.Impl.ISA.RV64.Number

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 8192

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard buf : Word}

/-- The live registers hold the original inputs, fresh byte and both end pointers. -/
def Ready (sp guard buf : Word) (r regs : Nat → Word) : Prop :=
  regs 2 = sp ∧ regs 3 = r 3 ∧ regs 4 = r 4 ∧ regs 18 = r 10 ∧ regs 23 = guard ∧
  regs 22 = buf ∧ regs 8 = buf + 1 ∧ regs 19 = buf + 1 ∧ regs 20 = r 11

private theorem low {n : Nat} (bound : n ≤ 16) :
    BitVec.ofNat 64 n >>> 8 = 0#64 := by
  interval_cases n <;> decide

set_option maxHeartbeats 1100000 in
-- Check the byte store and the three local vector stores in one trace.
/-- The first byte store and scratch writes reach the test of the last byte.
The loop exits because no higher bytes of the magnitude remain. -/
theorem payload {n : Nat} (bound : n ≤ 16) (num : r 11 = BitVec.ofNat 64 n)
    (mapped : Text.Mapped base coreRV64ScriptNum m)
    (safe : DisjointRead sp 144 base coreRV64ScriptNum.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (live : Across sp guard r regs) (ptr : regs 10 = buf)
    (dest : DataAccess p.writable buf 1)
    (ex : TextAccess p base coreRV64ScriptNum.size) :
    CheckedArrives p ⟨base + 192, regs, m⟩ (fun t =>
      t.pc = base + 232 ∧ Ready sp guard buf r t.regs ∧
      Framed (storeLE 1 m buf (r 11)) t.mem sp 24) := by
  obtain ⟨stack, gp, tp, vec, key, mag, sign, count, old, cap, byte⟩ := live
  have safe' : DisjointRead sp 24 base coreRV64ScriptNum.size :=
    fun i hi => le_trans (by decide : 24 ≤ 144) (safe i hi)
  rv_block mapped
  rw [count, ptr, byte, show buf + 0 = buf from BitVec.add_zero _]
  refine ⟨dest, ?_⟩
  have stored : Text.Mapped base coreRV64ScriptNum (storeLE 1 m buf (r 11)) := by
    intro i hi
    exact (dest.2.store_outside (p.protectedCode _ (ex.2.2 i hi)) m (r 11)).trans (mapped i hi)
  have initial : Framed (storeLE 1 m buf (r 11)) (storeLE 1 m buf (r 11)) sp 24 :=
    fun _ _ _ => rfl
  rv_block stored
  rw [count, ite_eq_right (by decide)]
  rv_block stored
  rw [old, ite_eq_right (by decide)]
  rv_block stored
  rw [stack, ← BitVec.add_zero sp]
  iterate 3 rv_spill stored safe' stack write aligned
  rename_i current done
  rw [mag, num, low bound, ite_eq_right (by decide)]
  simp only [BitVec.add_zero] at done ⊢
  refine ⟨_, .refl, rfl, ?_, ?_⟩
  · simp (config := { decide := true }) only [Ready, put_apply, ↓reduceIte, stack, gp, tp,
      vec, key, sign, cap, ptr, num, BitVec.add_comm 1 buf, true_and]
  · rw [← num]
    exact done

private theorem signed {n : Nat} (bound : n ≤ 16) :
    let x := BitVec.ofNat 64 n
    let value := (((x.truncate 32) <<< 24).signExtend 64).truncate 32
    ¬ ((value.sshiftRight 24).signExtend 64).toInt < 0 ∧ ¬ x.toInt < 0 := by
  interval_cases n <;> decide

/-- The shifts recover a nonnegative signed byte. The second test sees a
nonnegative original number, so neither branch writes another sign bit. -/
theorem sign {n : Nat} (bound : n ≤ 16) (num : r 11 = BitVec.ofNat 64 n)
    (mapped : Text.Mapped base coreRV64ScriptNum m)
    (ready : Ready sp guard buf r regs)
    (read : DataAccess p.readable buf 1) (stored : readLE m buf 1 = r 11)
    (ex : TextAccess p base coreRV64ScriptNum.size) :
    CheckedArrives p ⟨base + 232, regs, m⟩ (fun t =>
      t.pc = base + 252 ∧ t.mem = m ∧ Ready sp guard buf r t.regs) := by
  obtain ⟨stack, gp, tp, vec, key, data, last, cap, value⟩ := ready
  obtain ⟨msb, pos⟩ := signed bound
  rv_block mapped
  rw [last, BitVec.add_assoc, show (1 : Word) + -1 = 0#64 by decide, BitVec.add_zero]
  refine ⟨read, ?_⟩
  rw [stored, num, ite_eq_right (by simpa using msb)]
  rv_block mapped
  rw [value, num, ite_eq_right (by simpa using pos)]
  exact ⟨_, .refl, rfl, rfl, stack, gp, tp, vec, key, data, last, cap, value⟩

/-- The serializer writes the buffer and both end pointers to the output
vector and reaches the guard comparison with the same registers. -/
theorem install (mapped : Text.Mapped base coreRV64ScriptNum m)
    (ready : Ready sp guard buf r regs)
    (safe : DisjointRead (r 10) 24 base coreRV64ScriptNum.size)
    (write : Span p.writable (r 10) 24) (aligned : (r 10).toNat % 8 = 0)
    (ex : TextAccess p base coreRV64ScriptNum.size) :
    CheckedArrives p ⟨base + 252, regs, m⟩ (fun t =>
      t.pc = base + 60 ∧ t.mem = Output.install m (r 10) buf 1 ∧ t.regs = regs) := by
  obtain ⟨_, _, _, vec, _, data, last, cap, _⟩ := ready
  have initial : Framed m m (r 10) 24 := fun _ _ _ => rfl
  rv_block mapped
  rw [vec, ← BitVec.add_zero (r 10)]
  iterate 3 rv_spill mapped safe vec write aligned
  simp only [BitVec.add_zero, cap, last, data]
  exact ⟨_, .refl, rfl, rfl, rfl⟩

private theorem byte_value (m : Memory) (buf : Word) {n : Nat} (bound : n ≤ 16) :
    readLE (storeLE 1 m buf (BitVec.ofNat 64 n)) buf 1 = BitVec.ofNat 64 n := by
  rw [readByte]
  simp only [storeLE, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_lt_one, ↓reduceIte]
  interval_cases n <;> decide

/-- After a successful one-byte allocation for a value from one through 16,
the linked instructions install its ScriptNum encoding in the caller's vector.
Only the fresh byte and the two vector headers can change. -/
theorem encoded {n : Nat} (pos : 0 < n) (bound : n ≤ 16) (num : r 11 = BitVec.ofNat 64 n)
    (mapped : Text.Mapped base coreRV64ScriptNum m)
    (safe : DisjointRead sp 144 base coreRV64ScriptNum.size)
    (write : Span p.writable sp 144) (aligned : sp.toNat % 8 = 0)
    (live : Across sp guard r regs) (ptr : regs 10 = buf)
    (dest : DataAccess p.writable buf 1) (read : DataAccess p.readable buf 1)
    (apart : DisjointRead sp 144 buf 1) (sep : DisjointRead (r 10) 24 buf 1)
    (code : DisjointRead (r 10) 24 base coreRV64ScriptNum.size)
    (output : Span p.writable (r 10) 24) (align : (r 10).toNat % 8 = 0)
    (ex : TextAccess p base coreRV64ScriptNum.size) :
    CheckedArrives p ⟨base + 192, regs, m⟩ (fun t =>
      t.pc = base + 60 ∧ Ready sp guard buf r t.regs ∧
      Output.Holds t.mem (r 10) buf (buf + 1) (Script.ScriptNum.encode n) ∧
      ∃ heap, Framed (storeLE 1 m buf (r 11)) heap sp 24 ∧
        t.mem = Output.install heap (r 10) buf 1) := by
  obtain ⟨⟨pc, rs, heap⟩, run, atSign, ready, localWrites⟩ :=
    payload bound num mapped safe write aligned live ptr dest ex
  dsimp only at atSign ready localWrites
  subst pc
  have stored : readLE heap buf 1 = r 11 := by
    rw [localWrites _ _ (fun i hi => le_trans (by decide : 24 ≤ 144) (apart i hi)),
      num, byte_value _ _ bound]
  have image := run.mapped mapped ex.2
  obtain ⟨⟨pc, rs', heap'⟩, check, atInstall, same, next⟩ :=
    sign bound num image ready read stored ex
  dsimp only at atInstall same next
  subst pc heap'
  obtain ⟨⟨pc, rs'', out⟩, put, atExit, exactMem, held⟩ := install image next code output align ex
  dsimp only at atExit exactMem held
  subst pc rs'' out
  refine ⟨_, (run.trans check).trans put, rfl, next, ?_, heap, localWrites, rfl⟩
  have enc : Script.ScriptNum.encode n = [UInt8.ofNat n] := by
    interval_cases n <;> decide +kernel
  rw [enc]
  apply Output.install_holds (data := [UInt8.ofNat n]) sep
  intro i hi
  have : i = 0 := by simpa using hi
  subst i
  rw [readByte, num] at stored
  change heap (buf + 0#64) = (UInt8.ofNat n).toBitVec
  rw [BitVec.add_zero]
  change heap buf = BitVec.ofNat 8 n
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) stored

end BtcLean.Impl.ISA.RV64.Number
