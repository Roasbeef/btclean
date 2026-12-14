import BtcLean.Impl.ISA.RV64.ExecuteOpcode

/-!
  # Reading the active opcode on RV64

  The executeOpcode prologue saves the return link and the argument
  slice pointer. The disabled and reserved opcode tests use the first
  byte of the linked record. They accept bytes up to OP_TUCK except OP_VERIF
  and OP_VERNOTIF.

  Checked claims:
  * With sufficient stack the callee reaches the record load after
    saving the link and the payload pointer.
  * The linked tests pass for bytes 0 through 125 except 101 and 102.
  * With a bounded payload, empty conditional stack, nil Taproot
    context and minimal-data checks off, the call reaches dispatchOpcode.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp vm data val : Word}

/-- The two saved words on entry to executeOpcode. -/
def opcodeStores (m : Memory) (sp link data : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) link) (sp + 96) data

/-- The prologue writes the link and payload pointer and leaves
the record and engine registers intact. -/
theorem opcodeEntry (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead sp 104 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (write : Span p.writable sp 104) (align : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 72) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 72).toNat) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 48 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.mem = opcodeStores m sp (r 1) (r 12)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block image
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block image
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both writes remain inside the 72-byte frame and the argument
slots provided by Step. -/
theorem opcodeStores_framed (m : Memory) (sp link data : Word) :
    Framed m (opcodeStores m sp link data) sp 104 :=
  Framed.write (by decide) (Framed.write (by decide) (fun _ _ _ => rfl))

private theorem different {x y : Word} {k : Nat} (small : y.toNat ≤ k) (big : k < x.toNat) :
    x ≠ y := fun eq => by subst x; omega

/-- Bytes up to OP_TUCK other than OP_VERIF and OP_VERNOTIF pass
the disabled and always-illegal checks. -/
theorem eligibleOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (small : val.toNat ≤ 125) (verIf : 101 ≠ val) (verNotIf : 102 ≠ val) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = val ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  iterate 2
    rw [ite_eq_right (by
      intro cond
      have h := of_decide_eq_true cond
      simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at h
      omega)]
    rv_block mapped
  iterate 3
    rw [ite_eq_right (by rw [beq_iff_eq]; exact different small (by decide))]
    rv_block mapped
  rv_block mapped
  rw [ite_eq_right (by rw [beq_iff_eq]; exact verIf)]
  rv_block mapped
  rw [ite_eq_left (by rw [bne_iff_ne]; exact verNotIf)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A byte at most OP_16 passes the linked disabled-opcode and
reserved-opcode checks and reaches the Taproot context test. -/
theorem smallOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (small : val.toNat ≤ 96) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = val ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  exact eligibleOpcode mapped ex read byte (by omega)
    (different small (by decide)) (different small (by decide))

/-- With no Taproot context, an opcode through OP_16 skips the operation
counter. A payload at most 520 bytes long passes the element limit with
all three data registers unchanged. -/
theorem boundedElement (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (recordRead : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (ptr : r 10 = vm) (limit : (r 13).toInt ≤ 520) (op : r 5 = val) (small : val.toNat ≤ 96)
    (context : readLE m (vm + 424) 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 532 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [context, ite_eq_right (by decide)]
  rv_block mapped
  rw [op, ite_eq_left (by exact decide_eq_true small)]
  rv_block mapped
  rw [ite_eq_right (by exact fun lt => (not_lt_of_ge limit) (of_decide_eq_true lt))]
  rv_block mapped
  refine ⟨recordRead, ?_⟩
  rw [byte, ite_eq_left (by rw [bne_iff_ne]; exact different small (by decide))]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩

/-- With no Taproot context and an empty payload, an opcode through
OP_16 skips the operation counter and passes the 520-byte element
limit. Its live record is read again before the conditional check. -/
theorem smallElement (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (recordRead : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (ptr : r 10 = vm) (empty : r 13 = 0) (op : r 5 = val) (small : val.toNat ≤ 96)
    (context : readLE m (vm + 424) 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 532 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = 0 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  obtain ⟨t, run, check, stack, thread, engine, recPtr, data, len, cap, mem⟩ :=
    boundedElement mapped ex read align recordRead byte ptr (by rw [empty]; decide) op small context
  exact ⟨t, run, check, stack, thread, engine, recPtr, data, len.trans empty, cap, mem⟩

/-- An empty conditional stack with minimal-data checks disabled
reaches the linked dispatcher with the same receiver and payload. -/
theorem active (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (depth : readLE m (vm + 360) 8 = 0)
    (minimal : readLE m (vm + 312) 1 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 532, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase ∧ t.regs 1 = btcdRV64ExecuteOpcodeBase + 690 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  rv_block mapped
  simp only [ptr]
  iterate 2 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [depth, ite_eq_left (by decide)]
  rv_block mapped
  rw [ptr]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [minimal, ite_eq_left (by decide)]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
