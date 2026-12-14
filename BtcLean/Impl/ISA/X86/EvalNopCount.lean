import BtcLean.Impl.ISA.X86.EvalCopyReturn

/-!
  # The operation count for OP_NOP and OP_DUP in the linked x86-64 interpreter

  The base-script route checks the size of the published data and
  increments the counter for each opcode above OP_16.

  Checked claims:
  * The size and count checks charge one operation for opcodes 97 to 186.
  * Active opcodes excluding the bit-test range and OP_CODESEPARATOR
    reach dispatch when fewer than 201 operations have been charged.
  * The 202nd charge takes the operation count error branch.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh : Word} {n : Nat}

/-- A counted operation updates the four-byte counter in the
interpreter frame. -/
def charge (m : Memory) (sp : Word) :=
  storeLE 4 m (sp + 100#64) (readLE m (sp + 100#64) 4 + 1)

private theorem readCharge (m : Memory) (sp : Word)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n) :
    (readLE (charge m sp) (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) := by
  rw [charge, readLE_store32, BitVec.truncate, BitVec.setWidth_add _ _ (by decide),
    ← BitVec.truncate, count, BitVec.ofNat_add]
  rfl

set_option maxHeartbeats 1400000 in
-- Follow the linked size, version, count and branch checks.
/-- The checked opcode count increment selects the error path when
the count exceeds 201. Earlier operations continue at offset 589. -/
theorem chargeCounted {k : Nat} (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520)
    (op : readLE m (sp + 180#64) 4 = word k)
    (lo : 97 ≤ k) (hi : k ≤ 186)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n ≤ 201) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = (if n < 201 then base + 589 else base + 1025) ∧
      t.regs 6 = word k ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  x86_block mapped
  rw [success, ite_eq_right (by decide)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [Barrier.above, ite_eq_right (by simpa using size)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide), ?_⟩
  rw [version, op, ite_eq_left (by decide)]
  x86_block mapped
  have ext : ((word k).truncate 32).zeroExtend 64 = word k := by
    simp [word, ← BitVec.toNat_inj]
    omega
  rw [ext, ite_eq_right (by clear * - lo hi; simp [word, BitVec.toInt]; omega)]
  x86_block mapped
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  have store : UserSpan p.writable (sp + 100#64) 4 := Spend.xSlot write (by decide)
  refine ⟨⟨Spend.xSlot access (by decide), store⟩, ?_⟩
  have charged := readCharge m sp count
  have cur := mapStore (v := readLE m (sp + 100#64) 4 + 1) mapped ex store
  x86_block cur
  simp only [bp, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  unfold charge at charged
  rw [charged]
  by_cases room : n < 201
  · rw [ite_eq_left (by simp [← BitVec.toNat_inj]; omega), ite_eq_left room]
    exact ⟨(ex.2 589 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, charged, rfl, bp, rfl⟩
  have eq : n = 201 := by omega
  subst n
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  exact ⟨(ex.2 1025 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, charged, rfl, bp, rfl⟩

private theorem continueAt {s t : State} {post : State → Prop}
    (valid : s.pc.toNat < 2 ^ 47) (path : CheckedTrace p s t) (next : CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨_, u, more, done⟩ := next
  exact ⟨valid, u, path.trans more, done⟩

private theorem afterMask {x : Word} (mask : x < 126 ∨ 153 < x) (hi : x ≤ 186) :
    let a := ((x + -126).truncate 32).zeroExtend 64
    (!(decide (((a.truncate 32).zeroExtend 64).toNat <
      (((27 : Word).truncate 32).zeroExtend 64).toNat) ||
      (a.truncate 32).zeroExtend 64 == ((27 : Word).truncate 32).zeroExtend 64)) = true := by
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, ← BitVec.lt_def]
  bv_decide

private theorem notSeparator {k : Nat} (hi : k ≤ 186) (sep : k ≠ 171) :
    (!((word k).truncate 32).zeroExtend 64 == ((171 : Word).truncate 32).zeroExtend 64) = true := by
  simp [word, ← BitVec.toNat_inj]
  omega

private theorem opcodeSign {k : Nat} (hi : k ≤ 186) :
    (!decide (((word k).truncate 32).toInt < 0)) = true := by
  simp [word, BitVec.toInt]
  omega

private theorem abovePush {k : Nat} (lo : 97 ≤ k) (hi : k ≤ 186) :
    decide (((78 : Word).truncate 32).toInt < ((word k).truncate 32).toInt) = true := by
  simp [word, BitVec.toInt]
  omega

/-- An active opcode in the direct dispatch range reaches the linked
table lookup when the counter has room. The frame and script registers survive. -/
theorem countActive {k : Nat} (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520)
    (op : readLE m (sp + 180#64) 4 = word k)
    (lo : 97 ≤ k) (hi : k ≤ 186) (mask : k < 126 ∨ 153 < k) (sep : k ≠ 171)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 ∧ t.regs 6 = word k ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) := by
  obtain ⟨valid, ⟨pc, rs, flags, mem, seg⟩, path, dest, opcode, tls, same, charged, cur, fp,
      script⟩ := chargeCounted (f := f) (fs := fs) mapped bp access write success version
        size op lo hi count (by omega) ex
  dsimp only at dest opcode tls same charged cur fp script
  rw [ite_eq_left bound] at dest
  subst pc mem seg
  have image := preserve path mapped ex
  have bp' := fp.trans bp
  have current : (readLE (charge m sp) (sp + 112#64) 4).truncate 32 = -1 := by
    simp (disch := decide) only [charge, DisjointRead.read_field, active]
  apply continueAt valid path
  x86_block image
  simp only [opcode, zeroAdd]
  have outside : word k < 126 ∨ 153 < word k := by
    simp [BitVec.lt_def, word]
    omega
  rw [ite_eq_left (afterMask outside (by simp [BitVec.le_def, word]; omega))]
  x86_block image
  rw [opcode, ite_eq_left (notSeparator hi sep)]
  x86_block image
  simp (disch := decide) only [bp', zeroAdd, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, current]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block image
  rw [opcode, ite_eq_left (opcodeSign hi)]
  x86_block image
  rw [opcode, ite_eq_left (abovePush lo hi)]
  exact ⟨(ex.2 1094 (by decide +kernel)).1, _, .refl, rfl, opcode, rfl, rfl, charged, cur, fp,
    script⟩

/-- The checked opcode count increment selects the error path when
the 202nd OP_NOP is reached. Earlier OP_NOPs continue at offset 589. -/
theorem chargeNop (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520)
    (op : readLE m (sp + 180#64) 4 = 97)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n ≤ 201) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = (if n < 201 then base + 589 else base + 1025) ∧
      t.regs 6 = 97 ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) :=
  chargeCounted (k := 97) mapped bp access write success version size op (by decide) (by decide)
    count bound ex

/-- OP_NOP with fewer than 201 preceding counted operations reaches
the table lookup, preserving the frame and script registers. -/
theorem countNop (mapped : Mapped base body m) (bp : r 5 = sp + 1840)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable sp 1848)
    (success : r 0 = 1)
    (version : (readLE m (sp + 168#64) 4).truncate 32 = 0)
    (active : (readLE m (sp + 112#64) 4).truncate 32 = -1)
    (size : (readLE m (sp + 296#64) 8 - readLE m (sp + 288#64) 8).toNat ≤ 520)
    (op : readLE m (sp + 180#64) 4 = 97)
    (count : (readLE m (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 n)
    (bound : n < 201) (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 533, r, f, m, fs⟩ (fun t =>
      t.pc = base + 1094 ∧ t.regs 6 = 97 ∧ t.fsBase = fs ∧ t.mem = charge m sp ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 (n + 1) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12) :=
  countActive (k := 97) mapped bp access write success version active size op (by decide)
    (by decide) (by decide) (by decide) count bound ex

end BtcLean.Impl.ISA.X86.Eval
