import BtcLean.Impl.ISA.X86.ExecuteSecondToken

/-!
  # The counted OP_NOP path on x86-64

  OP_NOP is above OP_16. The method increments the operation count
  before looking up the handler. The linked jump table selects
  the shared NOP handler, which returns nil for OP_NOP.

  Checked claims:
  * With the count below 201 and an empty conditional stack the method
    reaches dispatch and increments the operation count.
  * The OP_NOP handler restores the opcode frame with both error
    words zero.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vm : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a
private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

open BtcLean.Impl.ISA.Tokenizer (word)

/-- The opcode method stores the new count before pushing
the return link for the dispatcher. -/
def nopStoresAt (m : Memory) (sp vm : Word) (count : Nat) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 376) (word count)) (sp + 40) (btcdAMD64ExecuteOpcodeBase + 624)

/-- The opcode method records the first counted operation and
pushes the return link for the dispatcher. -/
def nopStores (m : Memory) (sp vm : Word) : Memory :=
  nopStoresAt m sp vm 1

/-- The linked executeOpcode path checks the byte and the engine,
increments the operation count and issues the dispatch call. -/
def CountNop (p : Permissions) (n : Nat) : Prop :=
  ∀ {m : Memory} {r : Nat → Word} {f : Flags} {sp fs vm : Word},
    Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m →
    UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size →
    UserSpan p.readable (r 3) 1 → readLE m (r 3) 1 = 97 →
    UserSpan p.readable vm 440 → UserSpan p.writable vm 440 →
    DisjointRead vm 440 btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size →
    DisjointRead vm 440 (r 3) 1 → readLE m (vm + 376) 8 = word n →
    readLE m (vm + 424) 8 = 0 → readLE m (vm + 360) 8 = 0 →
    readLE m (vm + 312) 1 = 0 → r 0 = vm → r 4 = sp + 48 → UserSpan p.writable sp 440 →
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase ∧ t.regs 4 = sp + 40 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.mem = nopStoresAt m sp vm (n + 1))

/-- With fewer than 201 preceding operations, the linked count
check passes and OP_NOP reaches dispatchOpcode. -/
theorem countNopAt {n : Nat} (bound : n < 201) : CountNop p n := by
  intro m r f sp fs vm mapped ex read byte engine writable safe record count tap depth minimal
    ptr pos write
  x86_block mapped
  simp only [zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, ptr, tap]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  simp only [zeroAdd, ptr, count]
  refine ⟨Spend.xSlot engine (by decide), Spend.xSlot writable (by decide), ?_⟩
  have next : word n + 1 = word (n + 1) := (BitVec.ofNat_add ..).symm
  have valid : (word (n + 1)).toInt ≤ (201 : Word).toInt := by
    rw [Tokenizer.word_signed (by omega)]
    change ((n + 1 : Nat) : Int) ≤ 201
    omega
  rw [next]
  have image := mapped.afterStore 8 (word (n + 1)) (safe.storeField 376 8 (by decide))
  x86_block image
  rw [ite_eq_left (decide_eq_true valid)]
  x86_block image
  simp only [zeroAdd, addZero, (record.storeField 376 8 (by decide)).read_store, byte]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, depth]
  iterate 2 refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  simp (disch := decide) only [zeroAdd, ptr, DisjointRead.read_field, minimal]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  simp only [pos, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ptr, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- OP_NOP passes the disabled and reserved checks, increments
the operation count and reaches dispatchOpcode. -/
theorem countNop (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable (r 3) 1) (byte : readLE m (r 3) 1 = 97)
    (engine : UserSpan p.readable vm 440) (writable : UserSpan p.writable vm 440)
    (safe : DisjointRead vm 440 btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (record : DisjointRead vm 440 (r 3) 1) (count : readLE m (vm + 376) 8 = 0)
    (tap : readLE m (vm + 424) 8 = 0) (depth : readLE m (vm + 360) 8 = 0)
    (minimal : readLE m (vm + 312) 1 = 0) (ptr : r 0 = vm)
    (pos : r 4 = sp + 48) (write : UserSpan p.writable sp 440) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DispatchOpcodeBase ∧ t.regs 4 = sp + 40 ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = vm ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧ t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧
      t.mem = nopStores m sp vm) :=
  countNopAt (n := 0) (by decide) mapped ex read byte engine writable safe record count tap depth
    minimal ptr pos write

/-- The absolute entry for OP_NOP lies in the shared NOP handler. -/
theorem nopTarget : Opcode.target 97 = btcdAMD64DispatchOpcodeBase + 2699 := by decide +kernel

/-- The linked OP_NOP branch skips the policy-sensitive cases and
returns a nil error interface to executeOpcode. -/
theorem leaveNop (mapped : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode m)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (read : UserSpan p.readable sp 440) (top : r 4 = sp + (-64)) (op : r 2 = 97)
    (bp : readLE m (sp + 32#64) 8 = sp + 112)
    (link : readLE m (sp + 40#64) 8 = btcdAMD64ExecuteOpcodeBase + 624) :
    RunToRet (some p) ⟨btcdAMD64DispatchOpcodeBase + 2699, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 624 ∧ t.regs 4 = sp + 48 ∧ t.regs 5 = sp + 112 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = m ∧ t.regs 0 = 0 ∧ t.regs 3 = 0) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size) :=
    Need.some.mpr ex
  x86_block mapped
  rw [op, ite_eq_right (by decide)]
  x86_block mapped
  rw [op, ite_eq_left (by decide)]
  x86_block mapped
  simp only [top, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, bp, link]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), by decide,
    trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.X86.Execute
