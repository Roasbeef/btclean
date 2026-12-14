import BtcLean.Impl.ISA.RV64.ExecuteSecondToken

/-!
  # The counted OP_NOP path in RV64 Execute

  OP_NOP is the first byte above OP_16. The opcode method now
  increments the operation counter and tests the resulting count.

  Checked claims:
  * OP_NOP passes the disabled and reserved opcode checks.
  * Any counted non-separator byte increments a count below 201 and passes the limit.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp vm main val ra : Word}

/-- The linked disabled and reserved opcode comparisons pass OP_NOP. -/
theorem nopOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = 97) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = 97 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  exact eligibleOpcode mapped ex read byte (by decide) (by decide) (by decide)

open BtcLean.Impl.ISA.Tokenizer (word)

/-- The linked count check advances from n to n + 1, reaching
the conditional checks with the payload registers untouched. -/
def CountNop (p : Permissions) (n : Nat) : Prop :=
  ∀ {m : Memory} {vm : Word} {r : Nat → Word},
    Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m →
    TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size →
    DisjointRead vm 440 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size →
    Span p.readable vm 440 → Span p.writable vm 440 → vm.toNat % 8 = 0 →
    DataAccess p.readable (r 11) 1 → DisjointRead vm 440 (r 11) 1 →
    readLE m (r 11) 1 = 97 → r 10 = vm → r 5 = 97 → readLE m (vm + 424) 8 = 0 →
    readLE m (vm + 376) 8 = word n →
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 532 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = storeLE 8 m (vm + 376) (word (n + 1)))

/-- The legacy counter for opcodes above OP_16 increments and passes
the limit. A non-separator byte then reaches the conditional gate. -/
theorem chargeAt {n : Nat} (bound : n < 201) (high : 96 < val.toNat) (plain : 171 ≠ val) :
    Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m →
    TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size →
    DisjointRead vm 440 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size →
    Span p.readable vm 440 → Span p.writable vm 440 → vm.toNat % 8 = 0 →
    DataAccess p.readable (r 11) 1 → DisjointRead vm 440 (r 11) 1 →
    readLE m (r 11) 1 = val → r 10 = vm → r 5 = val → readLE m (vm + 424) 8 = 0 →
    readLE m (vm + 376) 8 = word n →
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 532 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = storeLE 8 m (vm + 376) (word (n + 1))) := by
  intro mapped ex safe read write align recordRead apart byte ptr op context count
  rv_block mapped
  rw [ptr, context]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [op, ite_eq_right (by simpa using high)]
  rv_block mapped
  simp only [ptr, count, store64]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  rw [show word n + 1 = word (n + 1) from BitVec.ofNat_add_ofNat n 1]
  have image := mapped.afterStore 8 (word (n + 1)) (safe.storeField 376 8 (by decide))
  rv_block image
  have fits : (word (n + 1)).toInt = (n + 1 : Nat) := by
    rw [word, ← BitVec.ofInt_natCast]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  rw [ite_eq_left (by
    simp only [fits, decide_eq_true_eq]
    change (_ : Int) ≤ 201
    omega)]
  rv_block image
  refine ⟨recordRead, ?_⟩
  erw [(apart.storeField 376 8 (by decide)).read_store, byte,
    ite_eq_left (by rw [bne_iff_ne]; exact plain)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩
/-- With fewer than 201 counted operations, OP_NOP increments
the counter and passes the legacy operation limit. -/
theorem countNopAt {n : Nat} (bound : n < 201) : CountNop p n := by
  intro m vm r
  exact chargeAt (val := 97) bound (by decide) (by decide)

/-- OP_NOP increases a zero operation count to one on the legacy
path and the live record passes the code separator comparison. -/
theorem countNop (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (safe : DisjointRead vm 440 btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : Span p.readable vm 440) (write : Span p.writable vm 440)
    (align : vm.toNat % 8 = 0) (recordRead : DataAccess p.readable (r 11) 1)
    (apart : DisjointRead vm 440 (r 11) 1) (byte : readLE m (r 11) 1 = 97)
    (ptr : r 10 = vm) (op : r 5 = 97) (context : readLE m (vm + 424) 8 = 0)
    (count : readLE m (vm + 376) 8 = 0) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 334, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 532 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = storeLE 8 m (vm + 376) 1) := by
  exact countNopAt (n := 0) (by decide) mapped ex safe read write align recordRead apart
    byte ptr op context count

end BtcLean.Impl.ISA.RV64.Execute
