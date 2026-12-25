import BtcLean.Impl.ISA.RV64.LoopDispatch

/-!
  # Runs of single blocks of btcd's RV64 dispatcher

  Checked claims:
  * If the image contains a block, then its instructions run from its offset.
  * The last block of an opcode restores the link and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- Compare two blocks. -/
def compareBlocks : (a b : Block) → Decidable (a = b)
  | .next op n tail, .next op' n' tail' =>
    have := compareBlocks tail tail'
    decidable_of_iff (op = op' ∧ n = n' ∧ tail = tail') (by simp)
  | .exit op n, .exit op' n' | .ret op n, .ret op' n' =>
    decidable_of_iff (op = op' ∧ n = n') (by simp)
  | .next .., .exit .. | .next .., .ret .. | .exit .., .next .. | .exit .., .ret ..
  | .ret .., .next .. | .ret .., .exit .. => isFalse nofun

/-- Blocks of instructions can be compared. -/
instance blockDecEq : DecidableEq Block := compareBlocks

/-- The dispatcher has this block of `size` bytes at an offset. -/
def Has (off size : Nat) (b : Block) : Prop :=
  off + size ≤ btcdRV64DispatchOpcode.size ∧ off % 2 = 0 ∧
    decodeBlock (region btcdRV64DispatchOpcode off size) [] 0 size = some b

/-- The kernel can compare a block with the image. -/
instance hasDecidable (off size : Nat) (b : Block) : Decidable (Has off size b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Restore the link and return. -/
def leaveBlock : Block :=
  .next (.load 1 2 8 0) 2 <| .next (.addi 2 2 104) 4 <| .ret (.jalr 0 1 0) 4

/-- A call returns to this offset, and the block there returns at once. -/
def Resumes (off : Nat) : Prop :=
  btcdRV64DispatchOpcodeBase + word off &&& ~~~1 = btcdRV64DispatchOpcodeBase + word off ∧
    Has off 10 leaveBlock

/-- The kernel can check the end of a block. -/
instance resumesDecidable (off : Nat) : Decidable (Resumes off) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The displacement of a call from the end of a block. -/
def callDisp (site : Nat) (fn : Word) : Word := fn - (btcdRV64DispatchOpcodeBase + word site)

/-- Pass the opcode record, the pushed bytes and the engine. -/
def opcodeBlock (off : Nat) (fn : Word) : Block :=
  .next (.add 5 0 10) 2 <| .next (.add 10 0 11) 2 <| .next (.add 11 0 12) 2 <|
    .next (.add 12 0 13) 2 <| .next (.add 13 0 14) 2 <| .next (.add 14 0 5) 2 <|
    .exit (.jal 1 (callDisp (off + 12) fn)) 4

/-- Pass the main stack and a number. -/
def stackBlock (off n : Nat) (fn : Word) : Block :=
  .next (.lb 0 10 0) 4 <| .next (.addi 10 10 288) 4 <| .next (.addi 11 0 (word n)) 2 <|
    .exit (.jal 1 (callDisp (off + 10) fn)) 4

variable {off n size : Nat} {fn : Word} {b : Block} {p : Permissions} {r : Nat → Word} {m : Memory}
  {post : State → Prop}

/-- Run one block of the dispatcher. -/
theorem Has.run (h : Has off size b)
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (ok : b.checkedPre (some p) (fun s => CheckedArrives p s post) post
      ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ post := by
  refine region_enter rfl image ex h.1 h.2.1 fun site eq mapped run => ?_
  subst eq
  refine checked_arrives_block mapped [] 0 size b h.2.2 rfl run ?_
  rwa [show btcdRV64DispatchOpcodeBase + BitVec.ofNat 64 off + BitVec.ofNat 64 0 =
    btcdRV64DispatchOpcodeBase + word off from BitVec.add_zero _]

/-- A call reaches its function. -/
theorem callDisp_lands (site : Nat) :
    btcdRV64DispatchOpcodeBase + word site + callDisp site fn = fn := by
  rw [callDisp, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The end of a block restores the link and returns. -/
theorem leave_run (h : Has off 10 leaveBlock)
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : DataAccess p.readable (r 2) 8) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = readLE m (r 2) 8 &&& ~~~1 ∧ t.regs 2 = r 2 + 104 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = r 10 ∧ t.mem = m := by
  refine h.run image ex ?_
  simp only [leaveBlock, Block.checkedPre, Need.some]
  exact ⟨by simpa [Allowed, reg] using read, trivial, trivial, by simp [execute, reg, put_apply],
    rfl, rfl, rfl, rfl⟩

/-- The block passes the opcode record, the pushed bytes and the engine. -/
theorem opcode_run (h : Has off 16 (opcodeBlock off fn))
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = fn ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + word (off + 16) ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧ t.regs 11 = r 12 ∧ t.regs 12 = r 13 ∧
        t.regs 13 = r 14 ∧ t.regs 14 = r 10 ∧ t.mem = m := by
  refine h.run image ex ?_
  simp only [opcodeBlock, Block.checkedPre, Need.some]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, _, .refl, ?_, ?_, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact (by simp [execute, word, BitVec.add_assoc, BitVec.ofNat_add] :
      _ = btcdRV64DispatchOpcodeBase + word (off + 12) + callDisp (off + 12) fn).trans
        (callDisp_lands _)
  · simp [execute, put_apply, word, BitVec.add_assoc, BitVec.ofNat_add]
  all_goals simp [execute, put_apply, reg]

/-- The block passes the main stack and a number. -/
theorem stack_run (h : Has off 14 (stackBlock off n fn))
    (image : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : p.readable (r 10)) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + word off, r, m⟩ fun t =>
      t.pc = fn ∧ t.regs 1 = btcdRV64DispatchOpcodeBase + word (off + 14) ∧ t.regs 2 = r 2 ∧
        t.regs 27 = r 27 ∧ t.regs 10 = r 10 + 288 ∧ t.regs 11 = word n ∧ t.mem = m := by
  refine h.run image ex ?_
  simp only [stackBlock, Block.checkedPre, Need.some]
  refine ⟨by simpa [Allowed, reg] using byte_access read, trivial, trivial, trivial, _, .refl, ?_,
    ?_, rfl, rfl, ?_, ?_, rfl⟩
  · exact (by simp [execute, word, BitVec.add_assoc, BitVec.ofNat_add] :
      _ = btcdRV64DispatchOpcodeBase + word (off + 10) + callDisp (off + 10) fn).trans
        (callDisp_lands _)
  · simp [execute, put_apply, word, BitVec.add_assoc, BitVec.ofNat_add]
  all_goals simp [execute, put_apply, reg]

end BtcLean.Impl.ISA.RV64.Loop
