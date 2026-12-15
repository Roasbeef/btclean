import BtcLean.Impl.ISA.RV64.ExecutePatternReserve

/-!
  # The measured signature copy call

  Checked claims:
  * The encoder saves the new header, length and capacity before
    requesting a move from the original signature pointer.
  * The linked trampoline passes all three words unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {ptr dst src len : Word}

/-- The saved result contains its pointer, capacity and length. -/
def patternResult (m : Memory) (sp ptr total : Word) : Memory :=
  let m := storeLE 8 m (sp + 80) ptr
  let m := storeLE 8 m (sp + 72) total
  storeLE 8 m (sp + 64) total

/-- The three result words affect only the 88-byte encoder frame. -/
theorem patternResult_frame : Framed m (patternResult m sp ptr len) sp 88 := by
  unfold patternResult
  repeat' apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- On the sufficient-capacity branch the copy starts at the first
byte following the newly written signature length field. -/
theorem patternMove (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess p btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (safe : DisjointRead sp 88 btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (write : Span p.writable sp 88) (aligned : sp.toNat % 8 = 0)
    (read : DataAccess p.readable (sp + 96) 8)
    (saved : readLE m (sp + 96) 8 = src)
    (stack : r 2 = sp) (width : r 5 = word (Spend.signatureHeader bytes).length)
    (cap : r 6 = word (Script.pushEncoding bytes).length)
    (ptrAt : r 10 = ptr) (total : r 11 = word (Script.pushEncoding bytes).length)
    (lenAt : r 13 = word bytes.length) :
    CheckedArrives p ⟨btcdRV64PushEncodingBase + 284, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveTrampolineBase ∧ t.regs 1 = btcdRV64PushEncodingBase + 300 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = ptr + word (Spend.signatureHeader bytes).length ∧
      t.regs 11 = src ∧ t.regs 12 = word bytes.length ∧
      t.mem = patternResult m sp ptr (word (Script.pushEncoding bytes).length)) := by
  iterate 3
    rv_block mapped
    simp only [stack, store64]
    apply frameStore mapped safe write aligned (by decide) (by decide)
    intro mapped
  rv_block mapped
  simp only [stack, ptrAt, width, lenAt, cap, total]
  refine ⟨read, _, .refl, rfl, rfl, stack, rfl, rfl, ?_, rfl, rfl⟩
  have gap : DisjointRead sp 88 (sp + 96) 8 := by
    intro i hi
    rw [BitVec.add_assoc, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    change 88 ≤ (96 + i % 2 ^ 64) % 2 ^ 64
    omega
  exact (patternResult_frame _ _ gap).trans saved

/-- The encoder's trampoline transfers control to the pinned
memmove entry with exactly the incoming arguments. -/
theorem patternMoveJump
    (mapped : Mapped btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline m)
    (ex : TextAccess p btcdRV64MemmoveTrampolineBase btcdRV64MemmoveTrampoline.size) :
    CheckedArrives p ⟨btcdRV64MemmoveTrampolineBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MemmoveBase ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.mem = m) := by
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
