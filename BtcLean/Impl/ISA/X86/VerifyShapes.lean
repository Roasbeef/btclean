import BtcLean.Impl.ISA.X86.VectorFrame
import BtcLean.Impl.ISA.X86.GetOpChecked
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.SpendImages

/-!
  # Linked x86-64 script template checks

  The size discriminates both short inline scripts and short external
  scripts. The latter store the length plus 29. Neither helper needs
  a payload read for lengths zero through three. At candidate lengths
  the leading numeric opcode rules out P2SH and an OP_NOP byte cannot
  encode the required witness program length.

  Checked claims:
  * The two helpers share the verifier's image bias.
  * Both return false on short scripts and restore the saved registers.
  * Both return false when a positive number precedes OP_NOP at
    each length that requires examining a candidate program.
  * A push opcode from 1 through 78 also rules out both templates.
  * The canary and return address survive the private frame writes.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {base sp fs data : Word} {r : Nat → Word} {m : Memory} {p : Permissions}
  {n : Nat} {f : Flags}

/-- Both relative calls reach the pinned template checks after relocation. -/
theorem shapeLocations (bias : Word) :
    let base := bias + coreAMD64VerifyScriptBase
    base + 0x265a0 = bias + coreAMD64IsPayToScriptHashBase ∧
    base + 0x26c60 = bias + coreAMD64IsWitnessProgramBase := by
  simp only [BitVec.add_assoc]
  exact ⟨rfl, rfl⟩

/-- The template check returns false to the caller and writes only
within its private frame. -/
def ShortReturn (r : Nat → Word) (m : Memory) (sp fs : Word) (n : Nat) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 0 ∧
  Framed m t.mem sp n

private theorem linkGap (sp : Word) (n : Nat) (small : n ≤ 72) :
    DisjointRead sp n (sp + BitVec.ofNat 64 n) 8 := by
  intro i hi
  rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- A candidate template has readable storage and begins with a
positive number followed by OP_NOP. Both bytes survive frame stores. -/
def NumberHead (p : Permissions) (m : Memory) (sp obj data : Word) (width len : Nat) : Prop :=
  UserSpan p.readable obj 8 ∧ DisjointRead sp width obj 32 ∧
  UserSpan p.readable data len ∧ DisjointRead sp width data len ∧
  81 ≤ (m data).toNat ∧ (m data).toNat ≤ 96 ∧ m (data + 1) = 97

/-- A readable candidate starts with a data push or with a
positive number and an OP_NOP in place of a valid program length. -/
def OffTemplate (p : Permissions) (m : Memory) (sp obj data : Word) (width len : Nat) : Prop :=
  UserSpan p.readable obj 8 ∧ DisjointRead sp width obj 32 ∧
  UserSpan p.readable data len ∧ DisjointRead sp width data len ∧
  1 ≤ (m data).toNat ∧ (m data).toNat ≤ 96 ∧
  ((m data).toNat ≤ 78 ∨ 81 ≤ (m data).toNat ∧ m (data + 1) = 97)

/-- A numeric head followed by OP_NOP cannot match a template. -/
theorem NumberHead.offTemplate {width : Nat} {obj : Word}
    (h : NumberHead p m sp obj data width n) : OffTemplate p m sp obj data width n := by
  obtain ⟨ptr, obj, read, gap, first, last, second⟩ := h
  exact ⟨ptr, obj, read, gap, by omega, last, .inr ⟨first, second⟩⟩

private theorem above (x y : Word) :
    (!(decide (x.toNat < y.toNat) || (x == y))) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, decide_eq_true_eq]
  rw [Ne, ← BitVec.toNat_inj]
  omega

private theorem byteMiss (b : BitVec 8) (le : b.toNat ≤ 96) :
    (!(b.zeroExtend 64 <<< 56 == (-87 : BitVec 8).zeroExtend 64 <<< 56)) = true := by
  have small : b ≤ 96 := BitVec.le_def.mpr le
  bv_decide

private theorem firstRead {heap : Memory} {width : Nat}
    (frame : Framed m heap sp width) (bytes : UserSpan p.readable data n)
    (gap : DisjointRead sp width data n) (live : 0 < n) :
    UserSpan p.readable data 1 ∧ readLE heap data 1 = (m data).zeroExtend 64 := by
  have access := bytes.field 0 1 (by omega)
  have first := frame.byte gap live
  rw [show data + word 0 = data from BitVec.add_zero data] at first
  rw [show data + BitVec.ofNat 64 0 = data from BitVec.add_zero data] at access
  exact ⟨access, by rw [BtcLean.Impl.Btcd.RiscV.readByte, first]⟩

/-- With at most 10000 bytes, a suitable head at candidate lengths
ensures that the P2SH check returns false for either storage mode. -/
theorem p2shMissWith (mapped : Mapped base coreAMD64IsPayToScriptHash m)
    (safe : DisjointRead sp 24 base coreAMD64IsPayToScriptHash.size)
    (read : UserSpan p.readable sp 32) (write : UserSpan p.writable sp 24)
    (stack : r 4 = sp + 24) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 24 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 10000)
    (head : 4 ≤ n → n ≤ 42 → OffTemplate p m sp (r 7) data 24 n)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 24 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 24) := by
  have initial : Framed m m sp 24 := fun _ _ _ => rfl
  have prefixRun : CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 22 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧
      (∀ j, j ≠ 0 → j ≠ 4 → t.regs j = r j) ∧ Framed m t.mem sp 24 ∧
      readLE t.mem (sp + 8#64) 8 = readLE m (fs + 40) 8) := by
    rw [← BitVec.add_zero base]
    x86_block mapped
    x86_frame stack
    refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
    refine ⟨(ex.2 22 (by decide +kernel)).1, _, .refl, rfl, rfl, ?_, ?_,
      Framed.write (by decide) initial, Scan.read_eight ..⟩
    · exact VectorFrame.addZero _
    intro j x y
    simp [put_apply, x, y]
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, path, addr, thread, top, old, frame, saved⟩ := prefixRun
  dsimp only at addr thread top old frame saved
  subst pc seg
  have image := frame.mapped safe mapped
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :=
    Need.some.mpr ex
  apply Returns.prepend path
  change RunToRet (some p) _ _
  have miss {regs : Nat → Word} (flags : Flags) (bp : regs 4 = sp)
      (keep : ∀ j, j ≠ 0 → j ≠ 4 → j ≠ 7 → regs j = r j) :
      RunToRet (some p) ⟨base + 35, regs, flags, heap, fs⟩ (ShortReturn r m sp fs 24) := by
    x86_block image
    simp only [bp, VectorFrame.zeroAdd]
    refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
    erw [saved, frame _ _ key, ite_eq_right (by simp)]
    x86_block image
    simp only [bp]
    refine ⟨Spend.xSlot read (by decide), ?_⟩
    rw [stack] at link
    erw [frame _ _ (linkGap sp 24 (by decide))]
    simp (config := { decide := true }) (disch := decide) only
      [ShortReturn, GetOp.Restored, put_apply, ↓reduceIte, keep, stack, and_true, frame]
    exact ⟨link, rfl, trivial, (BitVec.add_assoc ..).symm⟩
  x86_block image
  simp only [VectorFrame.zeroAdd, old 7 (by decide) (by decide)]
  refine ⟨size, ?_⟩
  rw [frame _ _ apart]
  rcases layout with ⟨raw, small, ptr⟩ | ⟨raw, ptr⟩
  · rw [raw, GetOp.low (by omega), GetOp.low (by omega), above,
      ite_eq_right (by simp [word]; omega)]
    x86_block image
    by_cases len : n = 23
    · rw [ite_eq_left (by rw [len]; decide +kernel)]
      x86_block image
      obtain ⟨pointer, whole, bytes, gap, first, last, _⟩ := head (by omega) (by omega)
      obtain ⟨readFirst, firstByte⟩ := firstRead frame bytes gap (by omega)
      simp only [VectorFrame.zeroAdd, VectorFrame.addZero, old 7 (by decide) (by decide)]
      rw [ptr]
      refine ⟨readFirst, ?_⟩
      rw [firstByte, ite_eq_left (byteMiss _ last)]
      exact miss _ (by simp [put_apply, top]) (by
        intro j h0 h4 _
        simp [put_apply, h0, old j h0 h4])
    · have ne : word n ≠ word 23 := by
        rw [Ne, ← BitVec.toNat_inj]
        simp only [word, BitVec.toNat_ofNat]
        omega
      rw [GetOp.low (by omega), ite_eq_right (by rw [beq_iff_eq]; exact ne)]
      exact miss _ (by simp [put_apply, top]) (by
        intro j h0 h4 _
        simp [put_apply, h0, old j h0 h4])
  · rw [raw, GetOp.low (by omega), GetOp.low (by omega), above,
      ite_eq_left (by simp [word]; omega)]
    x86_block image
    by_cases len : n = 23
    · rw [ite_eq_right (by rw [len]; decide +kernel)]
      x86_block image
      obtain ⟨pointer, whole, bytes, gap, first, last, _⟩ := head (by omega) (by omega)
      obtain ⟨readFirst, firstByte⟩ := firstRead frame bytes gap (by omega)
      simp only [VectorFrame.zeroAdd, VectorFrame.addZero, old 7 (by decide) (by decide)]
      have unmodified := frame _ _ (whole.field 0 8 (by decide))
      rw [BitVec.add_zero, ptr] at unmodified
      refine ⟨pointer, ?_⟩
      rw [unmodified]
      refine ⟨readFirst, ?_⟩
      rw [firstByte, ite_eq_left (byteMiss _ last)]
      exact miss _ (by simp [put_apply, top]) (by
        intro j h0 h4 h7
        simp [put_apply, h0, h7, old j h0 h4])
    · have ne : word (n + 29) ≠ word 52 := by
        rw [Ne, ← BitVec.toNat_inj]
        simp only [word, BitVec.toNat_ofNat]
        omega
      rw [GetOp.low (by omega),
        ite_eq_left (by rw [Bool.not_eq_true', beq_eq_false_iff_ne]; exact ne)]
      exact miss _ (by simp [put_apply, top]) (by
        intro j h0 h4 _
        simp [put_apply, h0, old j h0 h4])

/-- With at most 202 bytes, a numeric head at candidate lengths
ensures that the P2SH check returns false for either storage mode. -/
theorem p2shMiss (mapped : Mapped base coreAMD64IsPayToScriptHash m)
    (safe : DisjointRead sp 24 base coreAMD64IsPayToScriptHash.size)
    (read : UserSpan p.readable sp 32) (write : UserSpan p.writable sp 24)
    (stack : r 4 = sp + 24) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 24 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 202)
    (head : 4 ≤ n → n ≤ 42 → NumberHead p m sp (r 7) data 24 n)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 24 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 24) := by
  exact p2shMissWith mapped safe read write stack link size apart layout (by omega)
    (fun lo hi => (head lo hi).offTemplate) tls key ex

/-- The linked IsPayToScriptHash returns false on zero through three
script bytes. The only write is the canary spill in its private frame. -/
theorem shortP2SH (mapped : Mapped base coreAMD64IsPayToScriptHash m)
    (safe : DisjointRead sp 24 base coreAMD64IsPayToScriptHash.size)
    (read : UserSpan p.readable sp 32) (write : UserSpan p.writable sp 24)
    (stack : r 4 = sp + 24) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 24 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 3)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 24 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsPayToScriptHash.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 24) := by
  exact p2shMiss mapped safe read write stack link size apart layout (by omega)
    (fun _ _ => by omega) tls key ex


private def WitnessSaved (r : Nat → Word) (sp fs : Word) (heap : Memory) : Prop :=
  readLE heap (sp + 64#64) 8 = r 14 ∧ readLE heap (sp + 56#64) 8 = r 13 ∧
  readLE heap (sp + 48#64) 8 = r 12 ∧ readLE heap (sp + 40#64) 8 = r 5 ∧
  readLE heap (sp + 32#64) 8 = r 3 ∧ readLE heap (sp + 24#64) 8 = readLE heap (fs + 40) 8

private theorem witnessEntry (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (write : UserSpan p.writable sp 72) (stack : r 4 = sp + 72)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 36 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = r 7 ∧ t.regs 15 = r 15 ∧
      t.regs 0 = r 7 ∧
      Framed m t.mem sp 72 ∧ WitnessSaved r sp fs t.mem) := by
  have initial : Framed m m sp 72 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 5 x86_save mapped safe stack write
  rename_i after pushes
  x86_frame stack
  refine ⟨tls, Spend.xSlot write (by decide), ?_⟩
  apply VectorFrame.resume mapped safe
  · apply Framed.write
    · decide
    · exact pushes
  intro current filled
  refine ⟨(ex.2 36 (by decide +kernel)).1, _, .refl, rfl, rfl, VectorFrame.addZero _,
    rfl, rfl, rfl, filled, ?_⟩
  dsimp only
  unfold WitnessSaved
  simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight, true_and]
  exact (pushes _ _ key).trans (filled _ _ key).symm

private theorem belowEq (x y : Word) :
    (decide (x.toNat < y.toNat) || (x == y)) = decide (x.toNat ≤ y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

private theorem inWindow (n : Nat) (bound : n ≤ 10000) :
    let x := BitVec.zeroExtend 64 (BitVec.truncate 32 (0 + (word (n + 29) + (0 + -33))))
    decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 x)).toNat ≤
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (38 : Word))).toNat) =
      decide (4 ≤ n ∧ n ≤ 42) := by
  dsimp only
  apply decide_eq_decide.mpr
  rw [← BitVec.le_def]
  have exactSize : (word (n + 29)).toNat = n + 29 := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  have limits : 4 ≤ n ∧ n ≤ 42 ↔ 33 ≤ word (n + 29) ∧ word (n + 29) ≤ 71 := by
    simp only [BitVec.le_def, exactSize]
    change _ ↔ 33 ≤ n + 29 ∧ n + 29 ≤ 71
    omega
  rw [limits]
  have small : word (n + 29) ≤ 10029 := by
    rw [BitVec.le_def, exactSize]
    change n + 29 ≤ 10029
    omega
  generalize word (n + 29) = size at small ⊢
  bv_decide

private theorem nonzero (b : BitVec 8) (lo : 1 ≤ b.toNat) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 (BitVec.truncate 8 (b.zeroExtend 64)))) == 0) ≠ true := by
  have lower : 1 ≤ b := BitVec.le_def.mpr lo
  bv_decide

private theorem version (b : BitVec 8) (lo : 81 ≤ b.toNat) (hi : b.toNat ≤ 96) :
    decide (((15 : BitVec 8).zeroExtend 64 <<< 56).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (0 + (b.zeroExtend 64 + (0 + -81)))) <<<
        56).toNat) ≠ true := by
  rw [ne_eq, decide_eq_true_eq, ← BitVec.lt_def]
  have lower : 81 ≤ b := BitVec.le_def.mpr lo
  have upper : b ≤ 96 := BitVec.le_def.mpr hi
  bv_decide

private theorem pushVersion (b : BitVec 8) (hi : b.toNat ≤ 78) :
    decide (((15 : BitVec 8).zeroExtend 64 <<< 56).toNat <
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (0 + (b.zeroExtend 64 + (0 + -81)))) <<<
        56).toNat) = true := by
  rw [decide_eq_true_eq, ← BitVec.lt_def]
  have upper : b ≤ 78 := BitVec.le_def.mpr hi
  bv_decide

private theorem badLength (n : Nat) (small : n ≤ 42) :
    (!((97 : BitVec 8).zeroExtend 64 + 2 == word n)) = true := by
  rw [Bool.not_eq_true', beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj]
  change ¬99 = (word n).toNat
  simp only [word, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 450000 in
-- Each storage layout branches on size and checks the linked reads before the common return.
/-- With at most 10000 bytes, a push or a numeric opcode followed by
OP_NOP prevents any witness program from matching. -/
theorem witnessMissWith (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable sp 80) (write : UserSpan p.writable sp 72)
    (stack : r 4 = sp + 72) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 72 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 10000)
    (head : 4 ≤ n → n ≤ 42 → OffTemplate p m sp (r 7) data 72 n)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 72) := by
  obtain ⟨_, ⟨pc, rs, flags, heap, seg⟩, path, addr, thread, top, script, keep, arg,
      frame, saved⟩ :=
    witnessEntry (f := f) mapped safe write stack tls key ex
  dsimp only at addr thread top script keep arg frame saved
  subst pc seg
  have image := frame.mapped safe mapped
  have exec : Need (some p) (fun p => UserSpan p.executable base coreAMD64IsWitnessProgram.size) :=
    Need.some.mpr ex
  apply Returns.prepend path
  change RunToRet (some p) _ _
  have miss {regs : Nat → Word} {pc : Word} (flags : Flags) (bp : regs 4 = sp)
      (old : regs 15 = r 15) (atMiss : pc = base + 104 ∨ pc = base + 106 ∧ regs 1 = 0) :
      RunToRet (some p) ⟨pc, regs, flags, heap, fs⟩ (ShortReturn r m sp fs 72) := by
    obtain ⟨s14, s13, s12, s5, s3, guard⟩ := saved
    rcases atMiss with rfl | ⟨rfl, zero⟩
    all_goals
      x86_block image
      simp only [bp, VectorFrame.zeroAdd]
      refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
      erw [guard, ite_eq_right (by simp)]
      x86_block image
      simp only [bp, BitVec.reduceAdd]
      iterate 6 refine ⟨Spend.xSlot read (by decide), ?_⟩
      rw [stack] at link
      erw [frame _ _ (linkGap sp 72 (by decide))]
      simp (config := { decide := true }) (disch := decide) only
        [ShortReturn, GetOp.Restored, put_apply, ↓reduceIte, old, stack, and_true, frame,
          s14, s13, s12, s5]
      refine ⟨link, rfl, trivial, ?_⟩
      have restored : sp + 80#64 = sp + 72 + 8 ∧ readLE heap (sp + 32) 8 = r 3 :=
        ⟨(BitVec.add_assoc sp 72 8).symm, s3⟩
      first | exact restored | exact ⟨restored, by rw [zero]; rfl⟩
  x86_block image
  simp only [VectorFrame.zeroAdd, script]
  refine ⟨size, ?_⟩
  rw [frame _ _ apart]
  rcases layout with ⟨raw, small, ptr⟩ | ⟨raw, ptr⟩
  · rw [raw, GetOp.low (by omega), GetOp.low (by omega), above,
      ite_eq_right (by simp [word]; omega)]
    x86_block image
    rw [GetOp.low (by omega), belowEq]
    by_cases short : n ≤ 3
    · rw [ite_eq_left (by simp [word]; omega)]
      exact miss _ top keep (.inl rfl)
    rw [ite_eq_right (by simp [word]; omega)]
    x86_block image
    obtain ⟨pointer, whole, bytes, gap, first, last, second⟩ := head (by omega) (by omega)
    obtain ⟨readFirst, firstByte⟩ := firstRead frame bytes gap (by omega)
    simp only [VectorFrame.zeroAdd, VectorFrame.addZero, script]
    rw [ptr]
    refine ⟨readFirst, ?_⟩
    rw [firstByte, ite_eq_right (nonzero _ first)]
    x86_block image
    rcases second with push | ⟨number, second⟩
    · rw [above, ite_eq_left (pushVersion _ push)]
      exact miss _ (by exact top) (by exact keep) (.inr ⟨rfl, rfl⟩)
    rw [above, ite_eq_right (version _ number last)]
    x86_block image
    simp only [VectorFrame.zeroAdd, arg, ptr]
    have readNext := bytes.field 1 1 (by omega)
    have next := frame.byte gap (show 1 < n by omega)
    change heap (data + 1) = m (data + 1) at next
    refine ⟨readNext, ?_⟩
    rw [BtcLean.Impl.Btcd.RiscV.readByte, next, second, ite_eq_left (badLength n (by omega))]
    exact miss _ (by exact top) (by exact keep) (.inr ⟨rfl, rfl⟩)
  · rw [raw, GetOp.low (by omega), GetOp.low (by omega), above,
      ite_eq_left (by simp [word]; omega)]
    x86_block image
    rw [belowEq, inWindow n bound]
    by_cases ok : 4 ≤ n ∧ n ≤ 42
    · rw [ite_eq_left (by simp [ok])]
      x86_block image
      obtain ⟨pointer, whole, bytes, gap, first, last, second⟩ := head (by omega) (by omega)
      obtain ⟨readFirst, firstByte⟩ := firstRead frame bytes gap (by omega)
      simp only [VectorFrame.zeroAdd, VectorFrame.addZero, script]
      have unmodified := frame _ _ (whole.field 0 8 (by decide))
      rw [BitVec.add_zero, ptr] at unmodified
      refine ⟨pointer, ?_⟩
      rw [unmodified]
      refine ⟨readFirst, ?_⟩
      rw [firstByte, ite_eq_right (nonzero _ first)]
      x86_block image
      rcases second with push | ⟨number, second⟩
      · rw [above, ite_eq_left (pushVersion _ push)]
        exact miss _ (by exact top) (by exact keep) (.inr ⟨rfl, rfl⟩)
      rw [above, ite_eq_right (version _ number last)]
      x86_block image
      simp only [VectorFrame.zeroAdd]
      have unbias : word (n + 29) - 29 = word n := by
        rw [word, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel (word n) (word 29)
      rw [unbias, GetOp.low (by omega)]
      have readNext := bytes.field 1 1 (by omega)
      have next := frame.byte gap (show 1 < n by omega)
      change heap (data + 1) = m (data + 1) at next
      refine ⟨readNext, ?_⟩
      rw [BtcLean.Impl.Btcd.RiscV.readByte, next, second, ite_eq_left (badLength n (by omega))]
      exact miss _ (by exact top) (by exact keep) (.inr ⟨rfl, rfl⟩)
    rw [ite_eq_right (by simp [ok])]
    exact miss _ top keep (.inl rfl)

/-- With at most 202 bytes, a numeric opcode followed by OP_NOP
prevents the witness program length from matching any candidate. -/
theorem witnessMiss (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable sp 80) (write : UserSpan p.writable sp 72)
    (stack : r 4 = sp + 72) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 72 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 202)
    (head : 4 ≤ n → n ≤ 42 → NumberHead p m sp (r 7) data 72 n)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 72) := by
  exact witnessMissWith mapped safe read write stack link size apart layout (by omega)
    (fun lo hi => (head lo hi).offTemplate) tls key ex

/-- The linked IsWitnessProgram returns false on zero through three
bytes. Only the private 72-byte frame can change. -/
theorem shortWitness (mapped : Mapped base coreAMD64IsWitnessProgram m)
    (safe : DisjointRead sp 72 base coreAMD64IsWitnessProgram.size)
    (read : UserSpan p.readable sp 80) (write : UserSpan p.writable sp 72)
    (stack : r 4 = sp + 72) (link : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (size : UserSpan p.readable (r 7 + 28) 4) (apart : DisjointRead sp 72 (r 7 + 28) 4)
    (layout : Core.Storage m (r 7) data n) (bound : n ≤ 3)
    (tls : UserSpan p.readable (fs + 40) 8) (key : DisjointRead sp 72 (fs + 40) 8)
    (ex : UserSpan p.executable base coreAMD64IsWitnessProgram.size) :
    Returns p ⟨base, r, f, m, fs⟩ (ShortReturn r m sp fs 72) := by
  exact witnessMiss mapped safe read write stack link size apart layout (by omega)
    (fun _ _ => by omega) tls key ex

end BtcLean.Impl.ISA.X86.Verify
