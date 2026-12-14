import BtcLean.Impl.ISA.X86.EvalAfterRead
import BtcLean.Impl.ISA.X86.GetOpChecked
import BtcLean.Impl.ISA.Core.Storage

/-!
  # The x86-64 interpreter's call to GetScriptOp

  The initial loop setup stores the three references used by the
  reader. Each iteration reloads the script length, computes the end
  pointer and pushes a new return address.

  Checked claims:
  * The two counter initializations leave the flags between them intact.
  * The first iteration sets both counters to zero and starts active.
  * Both storage modes pass the represented end and three references
    to the pinned reader with the same return link.
-/

namespace BtcLean.Impl.ISA.X86.Eval

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Scan (Framed read_eight)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base sp fs stop : Word} {f : Flags}

/-- The relative call reaches the linked reader under any load bias. -/
theorem readerTarget (bias : Word) :
    bias + coreAMD64EvalScriptBase + 0xd3b0 = bias + coreAMD64GetOpBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The interpreter keeps the iterator, opcode and vector addresses in
three consecutive words across loop iterations. -/
def References (m : Memory) (sp : Word) : Prop :=
  readLE m (sp + 120#64) 8 = sp + 184#64 ∧ readLE m (sp + 128#64) 8 = sp + 180#64 ∧
  readLE m (sp + 136#64) 8 = sp + 288#64

private theorem writeLoop {heap : Memory} {off v : Word} {n : Nat}
    (fits : (off - 96#64).toNat + n ≤ 48) (frame : Framed m heap (sp + 96#64) 48) :
    Framed m (storeLE n heap (sp + off) v) (sp + 96#64) 48 := by
  have eq : sp + 96#64 + (off - 96#64) = sp + off := by
    rw [BitVec.add_assoc, BitVec.add_comm 96#64, BitVec.sub_add_cancel]
  rw [← eq]
  exact Framed.write fits frame

set_option maxHeartbeats 1000000 in
-- Check all seven stores before the first length test.
/-- Before the first read, the active loop initializes both counters,
the conditional depth and the three references. It preserves the flags. -/
theorem beginLoop (mapped : Mapped base body m) (safe : DisjointRead sp 1848 base body.size)
    (write : UserSpan p.writable sp 1848) (bp : r 5 = sp + 1840)
    (ex : UserSpan p.executable base body.size) (carry : Bool := false) :
    CheckedArrives p ⟨base + 408, r, f, m, fs⟩ (fun t =>
      t.pc = base + 490 ∧ t.fsBase = fs ∧ (∀ j, j ≠ 0 → t.regs j = r j) ∧
      References t.mem sp ∧ (readLE t.mem (sp + 112#64) 4).truncate 32 = -1 ∧
      (readLE t.mem (sp + 96#64) 4).truncate 32 = 0 ∧
      (readLE t.mem (sp + 100#64) 4).truncate 32 = 0 ∧
      (readLE t.mem (sp + 108#64) 4).truncate 32 = 0 ∧
      WithInputs carry (Framed m t.mem (sp + 96#64) 48)
        (readLE t.mem (sp + 104#64) 4 = readLE m (sp + 104#64) 4)) := by
  have area := safe.storeField 96 48 (by decide)
  have initial : Framed m m (sp + 96#64) 48 := fun _ _ _ => rfl
  x86_block mapped
  iterate 6
    x86_frame bp
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    apply VectorFrame.resume mapped area
    · apply writeLoop (by decide)
      assumption
    intro current kept
    x86_block current
  x86_frame bp
  refine ⟨Spend.xSlot write (by decide), (ex.2 490 (by decide +kernel)).1, _, .refl, rfl,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    WithInputs.intro (by apply writeLoop (by decide); assumption) ?_⟩
  · intro j hj
    simp [put_apply, hj]
  all_goals
    dsimp only
    simp (disch := decide) only [References, DisjointRead.read_field,
      read_eight, readLE_store32, true_and]
    try rfl

/-- At the reader's entry, RSP points to the pushed link. Four
argument registers contain the references and the computed script end. -/
def ReaderCall (base sp stop fs : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 0xd3b0 ∧ t.regs 4 = sp - 8 ∧ t.regs 7 = sp + 184#64 ∧
  t.regs 6 = stop ∧ t.regs 2 = sp + 180#64 ∧ t.regs 1 = sp + 288#64 ∧
  t.mem = storeLE 8 m (sp - 8) (base + 533) ∧ t.fsBase = fs ∧
  t.regs 5 = r 5 ∧ t.regs 12 = r 12

/-- Both inline storage and an external buffer reach the linked
GetScriptOp entry with the exact end pointer and all three references. -/
theorem callReader (mapped : Mapped base body m)
    (access : UserSpan p.readable sp 1848) (write : UserSpan p.writable (sp - 8) 8)
    (top : r 4 = sp) (bp : r 5 = sp + 1840)
    (refs : References m sp) (endAt : EndAt m (r 12) stop)
    (size : UserSpan p.readable (r 12 + 28) 4)
    (ptr : UserSpan p.readable (r 12) 8)
    (target : (base + 0xd3b0).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base body.size) :
    CheckedArrives p ⟨base + 490, r, f, m, fs⟩ (ReaderCall base sp stop fs r m) := by
  obtain ⟨data, n, header, bound, endPc⟩ := endAt
  obtain ⟨cur, op, vec⟩ := refs
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨size, ?_⟩
  rw [Barrier.above]
  rcases header with ⟨load, small, rfl⟩ | ⟨load, start⟩
  case' inl =>
    have le : (word n).toNat ≤ (28 : Word).toNat := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    simp only [load, GetOp.low (by omega : n < 2 ^ 32)]
    rw [ite_eq_right (by simpa using le)]
    x86_block mapped
  case' inr =>
    obtain ⟨large, len⟩ := Count.externalZ bound
    simp only [load, GetOp.low (by omega : n + 29 < 2 ^ 32)]
    rw [ite_eq_left (by simpa using large)]
    x86_block mapped
    simp only [zeroAdd, addZero, start]
    refine ⟨ptr, ?_⟩
    unfold Count.sx Count.zx at len
    rw [len]
    x86_block mapped
  all_goals
    simp only [bp, top, zeroAdd, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
      cur, op, vec]
    refine ⟨Spend.xSlot access (by decide), Spend.xSlot access (by decide),
      Spend.xSlot access (by decide), write, target, _, .refl, rfl, rfl, rfl, ?_, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
    exact (BitVec.add_comm (word n) _).trans endPc

end BtcLean.Impl.ISA.X86.Eval
