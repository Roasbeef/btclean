import BtcLean.Impl.ISA.X86.ExecuteEnabled

/-!
  # Counting opcodes on x86-64

  OP_NOP, OP_DUP and OP_HASH160 are above OP_16. The method increments the operation count
  before looking up the handler. The linked jump table selects
  the shared NOP handler, which returns nil for OP_NOP.

  Checked claims:
  * Eligible opcodes in 97..125 and 154..255, except 101, 102 and
    171, reach dispatch with a single added charge when the prior
    count is below 201.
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
def CountedOn (p : Permissions) (op : UInt8) (n : Nat) (m : Memory) : Prop :=
  ∀ {r : Nat → Word} {f : Flags} {sp fs vm : Word},
    Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m →
    UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size →
    UserSpan p.readable (r 3) 1 → readLE m (r 3) 1 = op.toBitVec.zeroExtend 64 →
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

/-- The count path for opcodes that need no further table read. -/
def Counted (p : Permissions) (op : UInt8) (n : Nat) : Prop :=
  ∀ {m : Memory}, CountedOn p op n m

/-- The counter path for OP_NOP. -/
def CountNop (p : Permissions) (n : Nat) : Prop := Counted p 97 n

private theorem via {s t : State} {P : State → Prop}
    (path : CheckedTrace p s t) (tail : CheckedArrives p t P) :
    ∃ v, CheckedTrace p s v ∧ P v := by
  obtain ⟨_, v, rest, ok⟩ := tail
  exact ⟨v, path.trans rest, ok⟩

/-- Once the disabled-opcode check reaches the reserved-byte test,
a counted non-reserved opcode other than CODESEPARATOR follows
the common dispatch path on a plain active script. -/
theorem countEnabled {op : UInt8} {n : Nat} (bound : n < 201)
    (lo : 96 < op.toNat) (legal : op.toNat ≠ 101 ∧ op.toNat ≠ 102)
    (ordinary : op.toNat ≠ 171) (gate : EnabledAt p op m) : CountedOn p op n m := by
  intro r f sp fs vm mapped ex read byte engine writable safe record count tap depth minimal
    ptr pos write
  obtain ⟨initial, ⟨pc, a, fl, mem, tls⟩, path, start, same, seg, value, kept⟩ :=
    gate (r := r) (f := f) (fs := fs) mapped ex read byte
  dsimp only at start same seg value kept
  subst pc mem tls
  refine ⟨initial, via path ?_⟩
  have eq : (op.toBitVec.zeroExtend 64).toNat = op.toNat := by simp
  have byteBound := op.toNat_lt
  have scaled : (op.toBitVec.zeroExtend 64 <<< 56).toNat = op.toNat * 2 ^ 56 := by
    rw [BitVec.toNat_shiftLeft]
    rw [eq]
    omega
  x86_block mapped
  rw [value]
  rw [ite_eq_right (by rw [beq_iff_eq]; intro h; rw [h] at scaled; simp at scaled; omega)]
  x86_block mapped
  rw [value]
  rw [ite_eq_left (by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h
    rw [h] at scaled
    simp at scaled
    omega)]
  x86_block mapped
  simp (disch := decide) only [kept, zeroAdd, ptr, tap]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  rw [value]
  rw [ite_eq_right (by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    rintro (h|h)
    · simp at h
      omega
    rw [h] at scaled
    simp at scaled
    omega)]
  x86_block mapped
  simp (disch := decide) only [kept, zeroAdd, ptr, count]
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
  simp (disch := decide) only [kept, zeroAdd, addZero,
    (record.storeField 376 8 (by decide)).read_store, byte]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro h
    rw [h] at scaled
    simp at scaled
    omega)]
  x86_block image
  simp (disch := decide) only [kept, zeroAdd, ptr, DisjointRead.read_field, depth]
  iterate 2 refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  simp (disch := decide) only [kept, zeroAdd, ptr, DisjointRead.read_field, minimal]
  refine ⟨Spend.xSlot engine (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  simp (disch := decide) only [kept, pos, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl, rfl, rfl, ?_, ?_, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · dsimp only
    decide
  all_goals
    simp (disch := decide) only [put_apply, ite_eq_right, kept, ptr]

/-- A counted opcode outside the disabled arithmetic range, other
than VERIF, VERNOTIF and CODESEPARATOR, takes the common dispatch
path on a plain active script. -/
theorem countedRange {op : UInt8} {n : Nat} (bound : n < 201)
    (lo : 96 < op.toNat) (range : op.toNat ≤ 125 ∨ 154 ≤ op.toNat)
    (legal : op.toNat ≠ 101 ∧ op.toNat ≠ 102) (ordinary : op.toNat ≠ 171) :
    Counted p op n := by
  intro m
  exact countEnabled bound lo legal ordinary (enabledRange range)

/-- With fewer than 201 preceding operations, any eligible byte
from OP_NOP through OP_TUCK reaches dispatchOpcode. -/
theorem countedAt {op : UInt8} {n : Nat} (bound : n < 201)
    (lo : 96 < op.toNat) (hi : op.toNat ≤ 125)
    (legal : op.toNat ≠ 101 ∧ op.toNat ≠ 102) : Counted p op n :=
  countedRange bound lo (.inl hi) legal (by omega)

/-- With fewer than 201 preceding operations, the linked count
check passes and OP_NOP reaches dispatchOpcode. -/
theorem countNopAt {n : Nat} (bound : n < 201) : CountNop p n := by
  exact countedAt (op := 97) bound (by decide) (by decide) (by decide)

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
