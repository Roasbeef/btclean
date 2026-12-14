import BtcLean.Impl.ISA.X86.ExecuteCondition

/-!
  # Testing a nonempty main stack on x86-64

  The final check skips the Taproot success shortcut, sees two
  exhausted scripts and tests the stack depth. A depth of one
  works with either value of the clean stack bit.

  Checked claims:
  * A plain completed engine with one item reaches PopBool for
    either value of the clean stack bit.
  * The final nonempty test passes for any depth from 1 to 1000.
  * PopBool calls nipN with index zero, passing the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (Plain)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm fs : Word} {f : Flags}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The condition check saves the loop base pointer and bypasses
the early exits for Taproot, unfinished scripts and witness v0. -/
theorem conditionEntry
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (safe : DisjointRead sp 440 btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (write : UserSpan p.writable sp 440) (read : UserSpan p.readable vm 440)
    (apart : DisjointRead sp 440 vm 440)
    (top : r 4 = sp + 376) (base : r 5 = sp + 400)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 376).toNat)
    (ptr : r 0 = vm) (final : r 3 = 1) (plain : Plain m vm 2) :
    CheckedArrives p ⟨btcdAMD64CheckErrorConditionBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 186 ∧ t.regs 4 = sp + 328 ∧
      t.regs 5 = sp + 368 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = vm ∧ t.regs 3 = 1 ∧ t.regs 1 = 0 ∧
      t.mem = storeLE 8 m (sp + 368) (sp + 400)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  obtain ⟨idx, size, _, legacy, tap⟩ := plain
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, base, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  rename_i image stored
  have keep (off : Word) (fits : off.toNat + 8 ≤ 440) :
      readLE (storeLE 8 m (sp + 368#64) (sp + 400)) (vm + off) 8 = readLE m (vm + off) 8 :=
    stored _ _ (by simpa using apart.field off.toNat 8 fits)
  simp (disch := decide) only [zeroAdd, ptr, keep, tap]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, keep, idx, size]
  iterate 2 refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block image
  rw [final, ite_eq_right (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, keep, legacy]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, final, rfl, rfl⟩
  dsimp only
  decide

/-- Both branches of the clean stack test continue to the final
nonempty-stack check when the main depth is one. -/
theorem cleanOne
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (read : UserSpan p.readable vm 440) (one : readLE m (vm + 296) 8 = 1)
    (ptr : r 0 = vm) (final : r 3 = 1) (nil : r 1 = 0) :
    CheckedArrives p ⟨btcdAMD64CheckErrorConditionBase + 186, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CheckErrorConditionBase + 292 ∧ t.regs 4 = r 4 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = vm ∧ t.mem = m) := by
  x86_block mapped
  rw [nil]
  x86_block mapped
  simp only [zeroAdd, ptr]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [final, ite_eq_right (by decide)]
  x86_block mapped
  generalize (if (((readLE m (vm + 0) 4).truncate 32).zeroExtend 64).getLsbD 5
    then (1 : Word) else 0) = bit
  split
  · refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl⟩
    dsimp only
    decide
  x86_block mapped
  simp only [zeroAdd, ptr, one]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ptr, rfl⟩
  dsimp only
  decide

/-- For any legal positive depth the final test calls PopBool
with the address of the engine's main stack. -/
theorem checkPopDepth {d : Nat}
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (read : UserSpan p.readable vm 440)
    (one : readLE m (vm + 296) 8 = word (d + 1)) (bound : d < 1000)
    (write : UserSpan p.writable sp 440) (ptr : r 0 = vm) (top : r 4 = sp + 328) :
    CheckedArrives p ⟨btcdAMD64CheckErrorConditionBase + 292, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PopBoolBase ∧ t.regs 4 = sp + 320 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧
      t.mem = storeLE 8 m (sp + 320) (btcdAMD64CheckErrorConditionBase + 314)) := by
  x86_block mapped
  simp only [zeroAdd, ptr, one]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  have signed : ((word (d + 1)).truncate 32).toInt = ↑(d + 1) := by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  rw [signed, ite_eq_right (by rw [decide_eq_true_eq]; omega)]
  x86_block mapped
  simp only [ptr, top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  dsimp only
  decide

/-- At depth one the final test calls PopBool with the address
of the engine's main stack. -/
theorem checkPop
    (mapped : Mapped btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition m)
    (ex : UserSpan p.executable btcdAMD64CheckErrorConditionBase btcdAMD64CheckErrorCondition.size)
    (read : UserSpan p.readable vm 440) (one : readLE m (vm + 296) 8 = 1)
    (write : UserSpan p.writable sp 440) (ptr : r 0 = vm) (top : r 4 = sp + 328) :
    CheckedArrives p ⟨btcdAMD64CheckErrorConditionBase + 292, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PopBoolBase ∧ t.regs 4 = sp + 320 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm + 288 ∧
      t.mem = storeLE 8 m (sp + 320) (btcdAMD64CheckErrorConditionBase + 314)) := by
  exact checkPopDepth (d := 0) mapped ex read one (by decide) write ptr top

/-- PopBool saves the caller base pointer and calls nipN for the
top stack entry, leaving its own return address in memory. -/
def popStores (m : Memory) (sp : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 312) (sp + 368)) (sp + 288) (btcdAMD64PopBoolBase + 22)

/-- The checked PopBool entry saves the supplied caller frame and
reaches nipN with the original stack receiver and index zero. -/
theorem callNipAt {caller : Word} (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (safe : DisjointRead sp 440 btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (write : UserSpan p.writable sp 440)
    (top : r 4 = sp + 320) (base : r 5 = caller)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 320).toNat) :
    CheckedArrives p ⟨btcdAMD64PopBoolBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = sp + 312 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = 0 ∧ t.mem =
        storeLE 8 (storeLE 8 m (sp + 312) caller) (sp + 288) (btcdAMD64PopBoolBase + 22)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, base, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The PopBool prologue passes the original main stack address to
nipN with index zero after the guard check. -/
theorem callNip (mapped : Mapped btcdAMD64PopBoolBase btcdAMD64PopBool m)
    (ex : UserSpan p.executable btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (safe : DisjointRead sp 440 btcdAMD64PopBoolBase btcdAMD64PopBool.size)
    (write : UserSpan p.writable sp 440)
    (top : r 4 = sp + 320) (base : r 5 = sp + 368)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 320).toNat) :
    CheckedArrives p ⟨btcdAMD64PopBoolBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64NipNBase ∧ t.regs 4 = sp + 288 ∧ t.regs 5 = sp + 312 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = 0 ∧ t.mem = popStores m sp) :=
  callNipAt mapped ex safe write top base guard room

end BtcLean.Impl.ISA.X86.Execute
