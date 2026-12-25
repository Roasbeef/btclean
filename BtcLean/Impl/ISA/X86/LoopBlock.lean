import BtcLean.Impl.ISA.X86.LoopDispatch

/-!
  # Runs of single blocks of btcd's x86-64 dispatcher

  The linker aligns some calls and returns with a NOP. The number of its bytes
  is a parameter of each block.

  Checked claims:
  * If the image contains a block, then its instructions run from its offset.
  * The last block of an opcode removes the frame and returns.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

/-- Compare two blocks. -/
def compareBlocks : (a b : Block) → Decidable (a = b)
  | .next op n tail, .next op' n' tail' =>
    have := compareBlocks tail tail'
    decidable_of_iff (op = op' ∧ n = n' ∧ tail = tail') (by simp)
  | .exit op n, .exit op' n' => decidable_of_iff (op = op' ∧ n = n') (by simp)
  | .ret, .ret => isTrue rfl
  | .next .., .exit .. | .next .., .ret | .exit .., .next .. | .exit .., .ret
  | .ret, .next .. | .ret, .exit .. => isFalse nofun

/-- Blocks of instructions can be compared. -/
instance blockDecEq : DecidableEq Block := compareBlocks

/-- The dispatcher has this block of `size` bytes at an offset. -/
def Has (off size : Nat) (b : Block) : Prop :=
  off + size ≤ btcdAMD64DispatchOpcode.size ∧
    decodeBlock (region btcdAMD64DispatchOpcode off size) [] 0 size = some b

/-- The kernel can compare a block with the image. -/
instance hasDecidable (off size : Nat) (b : Block) : Decidable (Has off size b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A NOP of `n` bytes, or no instruction. -/
def idle : Nat → Block → Block
  | 0, b => b
  | n + 1, b => .next .nop (n + 1) b

/-- Remove the frame and return. -/
def leaveBlock (n : Nat) : Block :=
  .next (.add true (.reg 4) (.imm 96)) 4 <| .next (.pop 5) 1 <| idle n .ret

/-- The block at this offset removes the frame and returns. -/
abbrev Resumes (off n : Nat) : Prop := Has off (6 + n) (leaveBlock n)

/-- The displacement of a call that ends at `site`. -/
def callDisp (site : Nat) (fn : Word) : Int :=
  (fn - (btcdAMD64DispatchOpcodeBase + word site)).toInt

/-- Pass the opcode record, the pushed bytes and the engine. -/
def opcodeBlock (off n : Nat) (fn : Word) : Block :=
  .next (.mov true (.reg 2) (.reg 0)) 3 <| .next (.mov true (.reg 0) (.reg 3)) 3 <|
    .next (.mov true (.reg 3) (.reg 1)) 3 <| .next (.mov true (.reg 1) (.reg 7)) 3 <|
    .next (.mov true (.reg 7) (.reg 6)) 3 <| .next (.mov true (.reg 6) (.reg 2)) 3 <|
    idle n <| .exit (.call (callDisp (off + 23 + n) fn)) 5

/-- Pass the main stack and a number. -/
def stackBlock (off k : Nat) (fn : Word) : Block :=
  .next (.testByte (.mem false (some 0) none 0 0) 0) 2 <|
    .next (.add true (.reg 0) (.imm 288)) 6 <| .next (.mov false (.reg 3) (.imm (word k))) 5 <|
    .exit (.call (callDisp (off + 18) fn)) 5

variable {off n k size : Nat} {fn sp g : Word} {b : Block} {p : Permissions} {s : State}
  {post work : State → Prop}

/-- Run one block of the dispatcher. -/
theorem Has.run (h : Has off size b)
    (image : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (at_ : s.pc = btcdAMD64DispatchOpcodeBase + word off)
    (ok : b.accessPre (some p) (fun t => CheckedArrives p t post) post s) :
    CheckedArrives p s post := by
  obtain ⟨pc, r, f, m, fs⟩ := s
  obtain rfl : pc = btcdAMD64DispatchOpcodeBase + word off := at_
  have run := checked_arrives_block (region_mapped image off size) [] 0 size b h.2
    (r := r) (f := f) (fs := fs) (region_span ex h.1) (post := post)
  rw [show btcdAMD64DispatchOpcodeBase + BitVec.ofNat 64 off + BitVec.ofNat 64 0 =
    btcdAMD64DispatchOpcodeBase + word off from BitVec.add_zero _] at run
  exact run ok

/-- A NOP only moves the program counter. -/
theorem idle_pre {mode : Option Permissions}
    (ok : b.accessPre mode work post { s with pc := s.pc + BitVec.ofNat 64 n }) :
    (idle n b).accessPre mode work post s := by
  cases n with
  | zero => rwa [show s.pc + BitVec.ofNat 64 0 = s.pc from BitVec.add_zero _] at ok
  | succ n =>
    simp only [idle, Block.accessPre, Allowed, Need.trivial, execute, requireStep, true_and]
    exact ok

/-- A call reaches its function. -/
theorem callDisp_lands (site : Nat) :
    btcdAMD64DispatchOpcodeBase + word site + BitVec.ofInt 64 (callDisp site fn) = fn := by
  rw [callDisp, BitVec.ofInt_toInt, BitVec.add_comm, BitVec.sub_add_cancel]

/-- The end of a block removes the frame and returns. -/
theorem leave_run (h : Resumes off n)
    (image : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (run : Runs (btcdAMD64DispatchOpcodeBase + word off) sp g s)
    (read : UserSpan p.readable sp 112)
    (canonical : (readLE s.mem (sp + word 104) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t =>
      Runs (readLE s.mem (sp + word 104) 8) (sp + word 112) g t ∧ t.regs 0 = s.regs 0 ∧
        t.regs 3 = s.regs 3 ∧ t.mem = s.mem := by
  refine Has.run h image ex run.pc ?_
  have one : sp + 96 + 8 = sp + word 104 := by rw [BitVec.add_assoc]; rfl
  have two : sp + word 104 + 8 = sp + word 112 := by rw [BitVec.add_assoc]; rfl
  simp only [leaveBlock, Block.accessPre, Allowed, Operand.permitted, Operand.modify, Need.some,
    execute, requireStep, write, source, resize, put_apply, run.stack, true_and, ↓reduceIte,
    and_self]
  refine ⟨read.field 96 8 (by decide), idle_pre ?_⟩
  simp only [Block.accessPre, Allowed, Need.some, execute, requireStep, put_apply, ↓reduceIte,
    Nat.reduceEqDiff, one, two]
  exact ⟨read.field 104 8 (by decide), canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    trivial, trivial, trivial⟩

/-- The block passes the opcode record, the pushed bytes and the engine. -/
theorem opcode_run (h : Has off (23 + n) (opcodeBlock off n fn))
    (image : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (run : Runs (btcdAMD64DispatchOpcodeBase + word off) sp g s)
    (link : UserSpan p.writable (sp - 8) 8) (low : fn.toNat < 2 ^ 47) :
    CheckedArrives p s fun t =>
      Enters fn (btcdAMD64DispatchOpcodeBase + word (off + 23 + n)) sp g s.mem t ∧
        t.regs 0 = s.regs 3 ∧ t.regs 3 = s.regs 1 ∧ t.regs 1 = s.regs 7 ∧ t.regs 7 = s.regs 6 ∧
        t.regs 6 = s.regs 0 := by
  refine Has.run h image ex run.pc ?_
  have next : btcdAMD64DispatchOpcodeBase + word off + BitVec.ofNat 64 3 + BitVec.ofNat 64 3 +
      BitVec.ofNat 64 3 + BitVec.ofNat 64 3 + BitVec.ofNat 64 3 + BitVec.ofNat 64 3 +
      BitVec.ofNat 64 n + BitVec.ofNat 64 5 =
      btcdAMD64DispatchOpcodeBase + word (off + 23 + n) := by
    simp only [word, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  simp only [opcodeBlock, Block.accessPre, Allowed, Operand.permitted, Need.some,
    execute, requireStep, write, source, resize, put_apply, true_and, ↓reduceIte, and_self,
    Nat.reduceEqDiff]
  refine idle_pre ?_
  simp only [Block.accessPre, Allowed, Need.some, execute, requireStep, put_apply, ↓reduceIte,
    Nat.reduceEqDiff, run.pc, run.stack, next, callDisp_lands]
  refine ⟨link, low, _, .refl, ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_⟩ <;>
    simp [put_apply, run.thread, run.low, run.high]

/-- The block passes the main stack and a number. -/
theorem stack_run (h : Has off 18 (stackBlock off k fn))
    (image : Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem)
    (ex : UserSpan p.executable btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode.size)
    (run : Runs (btcdAMD64DispatchOpcodeBase + word off) sp g s)
    (link : UserSpan p.writable (sp - 8) 8) (low : fn.toNat < 2 ^ 47)
    (read : UserSpan p.readable (s.regs 0) 1) (small : k < 2 ^ 32) :
    CheckedArrives p s fun t =>
      Enters fn (btcdAMD64DispatchOpcodeBase + word (off + 18)) sp g s.mem t ∧
        t.regs 0 = s.regs 0 + 288 ∧ t.regs 3 = word k := by
  refine Has.run h image ex run.pc ?_
  have next : btcdAMD64DispatchOpcodeBase + word off + BitVec.ofNat 64 2 + BitVec.ofNat 64 6 +
      BitVec.ofNat 64 5 + BitVec.ofNat 64 5 = btcdAMD64DispatchOpcodeBase + word (off + 18) := by
    simp only [word, BitVec.add_assoc, ← BitVec.ofNat_add]
  have self : (0 : Word) + s.regs 0 + (0 : Word) <<< 0 + 0 = s.regs 0 := by simp
  simp only [stackBlock, Block.accessPre, Allowed, Operand.permitted, Operand.modify, Need.some,
    execute, requireStep, write, source, resize, put_apply, true_and, ↓reduceIte, and_self,
    Nat.reduceEqDiff, run.pc, run.stack, next, callDisp_lands, addressOf, Option.map,
    Option.getD, Bool.false_eq_true]
  refine ⟨by rwa [self], link, low, _, .refl, ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · simp [put_apply]
  · simp [put_apply, run.thread]
  · simp [put_apply, run.low]
  · simp [put_apply, run.high]
  · simp [put_apply]
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.X86.Loop
