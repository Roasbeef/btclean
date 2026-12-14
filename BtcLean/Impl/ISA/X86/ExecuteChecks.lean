import BtcLean.Impl.ISA.X86.ExecuteOpcode

/-!
  # Initial opcode checks on x86-64

  The linked method reads the opcode byte from the current record.
  Bytes up to OP_16 bypass the disabled and reserved cases. Such
  opcodes skip the count update and test the 520-byte payload limit.

  Checked claims:
  * The prologue spills the frame pointer and the payload pointer.
  * A byte at most OP_16 passes the disabled and reserved tests.
  * With the initial engine state, the method calls dispatchOpcode.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vm : Word} {op : UInt8}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a
private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

/-- The two saved words on entry to executeOpcode. -/
def opcodeStores (m : Memory) (sp bp data : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 112) bp) (sp + 144) data

/-- The prologue saves the frame pointer and payload pointer,
leaving the receiver and three payload registers intact. -/
theorem opcodeEntry (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (safe : DisjointRead sp 440 btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (write : UserSpan p.writable sp 440)
    (stack : r 4 = sp + 120) (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 120).toNat) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 23 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧
      t.regs 6 = r 6 ∧ t.mem = opcodeStores m sp (r 5) (r 1)) := by
  have initial : Framed m m sp 440 := fun _ _ _ => rfl
  x86_block mapped
  simp only [zeroAdd, stack]
  refine ⟨guard, ?_⟩
  rw [ite_eq_right (above room)]
  x86_block mapped
  simp only [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  x86_execute_store mapped safe write
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- Both prologue writes lie within the shared stack. -/
theorem opcodeStores_framed (m : Memory) (sp bp data : Word) :
    Framed m (opcodeStores m sp bp data) sp 440 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

/-- An opcode up to OP_16 with a payload of at most 520 bytes
reaches the dispatch call with the payload registers unchanged. -/
theorem boundedOpcode (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable (r 3) 1) (byte : readLE m (r 3) 1 = op.toBitVec.zeroExtend 64)
    (small : op.toNat ≤ 96) (engine : UserSpan p.readable vm 440)
    (tap : readLE m (vm + 424) 8 = 0) (depth : readLE m (vm + 360) 8 = 0)
    (minimal : readLE m (vm + 312) 1 = 0) (ptr : r 0 = vm) (len : (r 7).toNat ≤ 520)
    (pos : r 4 = sp + 48) (write : UserSpan p.writable sp 440) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase ∧ t.regs 4 = sp + 40 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.mem = storeLE 8 m (sp + 40) (btcdAMD64ExecuteOpcodeBase + 624)) := by
  x86_block mapped
  simp only [zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  have low : (op.toBitVec.zeroExtend 64).toNat ≤ 96 := by
    simpa using small
  have high : (27 : Word).toNat < (op.toBitVec.zeroExtend 64 + -126).toNat := by
    rw [BitVec.toNat_add]
    change 27 < ((op.toBitVec.zeroExtend 64).toNat + 18446744073709551490) % 2 ^ 64
    omega
  rw [ite_eq_left (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (above high))]
  x86_block mapped
  have bound : (op.toBitVec.zeroExtend 64 <<< 56).toNat ≤ 96 * 2 ^ 56 := by
    rw [BitVec.toNat_shiftLeft]
    omega
  rw [ite_eq_right (by
    rw [beq_iff_eq]
    intro h
    rw [h] at bound
    revert bound
    decide)]
  x86_block mapped
  rw [ite_eq_left (by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h
    rw [h] at bound
    revert bound
    decide)]
  x86_block mapped
  simp only [zeroAdd, ptr, tap]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  rw [ite_eq_left (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rcases lt_or_eq_of_le bound with lt | eq
    · exact .inl lt
    exact .inr (BitVec.eq_of_toNat_eq eq))]
  x86_block mapped
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.reduceToNat]
    split_ifs <;> omega)]
  x86_block mapped
  simp only [zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h
    rw [h] at bound
    revert bound
    decide)]
  x86_block mapped
  simp only [zeroAdd, ptr, depth]
  iterate 2 refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, ptr, minimal]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [pos, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ptr, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- An opcode no greater than OP_16 reaches the dispatch call
with an empty payload on the initial engine path. -/
theorem smallOpcode (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable (r 3) 1) (byte : readLE m (r 3) 1 = op.toBitVec.zeroExtend 64)
    (small : op.toNat ≤ 96) (engine : UserSpan p.readable vm 440)
    (tap : readLE m (vm + 424) 8 = 0) (depth : readLE m (vm + 360) 8 = 0)
    (minimal : readLE m (vm + 312) 1 = 0) (ptr : r 0 = vm) (len : r 7 = 0)
    (pos : r 4 = sp + 48) (write : UserSpan p.writable sp 440) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase ∧ t.regs 4 = sp + 40 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.mem = storeLE 8 m (sp + 40) (btcdAMD64ExecuteOpcodeBase + 624)) := by
  exact boundedOpcode mapped ex read byte small engine tap depth minimal ptr
    (by rw [len]; decide) pos write

end BtcLean.Impl.ISA.X86.Execute
