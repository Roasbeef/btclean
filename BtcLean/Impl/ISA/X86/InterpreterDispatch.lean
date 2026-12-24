import BtcLean.Impl.ISA.Dispatch
import BtcLean.Impl.ISA.X86.InterpreterClassify

/-!
  # The jump to the handler of an opcode on x86-64

  Opcodes from 79 on are looked up in a table of offsets.

  Checked claims:
  * Each counted opcode of a simple script reaches its handler without any
    change to memory.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp : Word} {r : Nat → Word} {f : Flags}
  {op count i : Nat}

/-- The handler of each counted opcode of a simple script. -/
def handler (op : Nat) : Word :=
  if op = 0x76 then evalEntry + 6656
  else if op = 0xa9 then evalEntry + 2564
  else if op = 0xac then evalEntry + 3420
  else evalEntry + 3342

/-- The counted opcodes of a simple script. -/
abbrev Named (op : Nat) : Prop := op ∈ [0x76, 0xa9, 0x87, 0x88, 0xac]

/-- The offset stored in the table for the opcode `79 + i`. -/
private def offset (i : Nat) : Word :=
  readLE (Btcd.RiscV.Text.text 0#64 coreAMD64EvalDispatch) (BitVec.ofNat 64 (4 * i)) 4

/-- The jump reads one entry of the table. -/
private theorem jump {a b : Word} {post : State → Prop} (i : Nat)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432) (inside : 4 * i + 4 ≤ 432)
    (at_ : a = coreAMD64EvalDispatchBase + BitVec.ofNat 64 (4 * i))
    (next : CheckedArrives p ⟨((offset i).truncate 32).signExtend 64 + b, r, f, m, fs⟩
      post) :
    UserSpan p.readable a 4 ∧
      CheckedArrives p ⟨((readLE m a 4).truncate 32).signExtend 64 + b, r, f, m, fs⟩ post := by
  rw [at_, dispatch_offset table (by decide +kernel) inside]
  exact ⟨read.field (4 * i) 4 inside, next⟩

set_option hygiene false in
local macro "run_blocks " n:num "[" facts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  iterate $n
    x86_block linked
    try x86_norm [top, frame, code, counted, low, low202, less,
      enabled, Bool.not_false, ↓reduceIte, $facts,*]
    try first
      | rw [ite_eq_left (by decide)]
      | rw [ite_eq_right (by decide)]
    try with_reducible refine And.intro (by stack_access room) ?_
  x86_block linked
  x86_norm [code]))

/-- These opcodes are not in the range of the disabled ones. -/
private theorem direct (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (code : r 6 = word op)
    (named : op ∈ [0x76, 0xa9, 0xac])
    (counted : readLE m (sp + 100#64) 4 = word count) (few : count ≤ 201)
    (enabled : readLE m (sp + 112#64) 4 = 4294967295#64) :
    CheckedArrives p ⟨evalEntry + 1008, r, f, m, fs⟩ (fun t =>
      t.pc = handler op ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 6 = word op ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1008 = Piece.loop.base + 518 by decide]
  have less : (word count == 202#64) = false := by
    have := Counts.same (n := count) (k := 202) (by omega) (by decide)
    rw [show word 202 = 202#64 from rfl] at this
    rw [this]
    simp
    omega
  have low := Counts.low (n := count) (by omega)
  have low202 : BitVec.zeroExtend 64 (BitVec.truncate 32 202#64) = 202#64 := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with rfl | rfl | rfl
  · run_blocks 7 []
    refine jump 39 table read (by decide) (by decide) ?_
    exact ⟨by dsimp only; decide +kernel, _, .refl, by dsimp only; decide +kernel, rfl, top,
      frame, rfl, rfl, code, rfl⟩
  · run_blocks 7 []
    refine jump 90 table read (by decide) (by decide) ?_
    exact ⟨by dsimp only; decide +kernel, _, .refl, by dsimp only; decide +kernel, rfl, top,
      frame, rfl, rfl, code, rfl⟩
  · run_blocks 7 []
    refine jump 93 table read (by decide) (by decide) ?_
    exact ⟨by dsimp only; decide +kernel, _, .refl, by dsimp only; decide +kernel, rfl, top,
      frame, rfl, rfl, code, rfl⟩

/-- The two comparisons lie between the disabled opcodes. -/
private theorem listed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (named : op ∈ [0x87, 0x88])
    (counted : readLE m (sp + 100#64) 4 = word count) (few : count ≤ 201)
    (enabled : readLE m (sp + 112#64) 4 = 4294967295#64) :
    CheckedArrives p ⟨evalEntry + 1008, r, f, m, fs⟩ (fun t =>
      t.pc = handler op ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 6 = word op ∧ t.mem = m) := by
  have ex := (linked.piece .loop).2
  replace linked := (linked.piece .loop).1
  simp only [Piece.image] at linked ex
  rw [show evalEntry + 1008 = Piece.loop.base + 518 by decide]
  have less : (word count == 202#64) = false := by
    have := Counts.same (n := count) (k := 202) (by omega) (by decide)
    rw [show word 202 = 202#64 from rfl] at this
    rw [this]
    simp
    omega
  have low := Counts.low (n := count) (by omega)
  have low202 : BitVec.zeroExtend 64 (BitVec.truncate 32 202#64) = 202#64 := by decide
  have clear (x : Word) : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 (x &&& ~~~255#64 ||| 1#64)))) == 0#64) = false := by
    bv_decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at named
  rcases named with rfl | rfl
  · run_blocks 5 [clear, Bool.false_eq_true]
    refine jump 56 table read (by decide) (by decide) ?_
    exact ⟨by dsimp only; decide +kernel, _, .refl, by dsimp only; decide +kernel, rfl, top,
      frame, rfl, rfl, code, rfl⟩
  · run_blocks 5 [clear, Bool.false_eq_true]
    refine jump 57 table read (by decide) (by decide) ?_
    exact ⟨by dsimp only; decide +kernel, _, .refl, by dsimp only; decide +kernel, rfl, top,
      frame, rfl, rfl, code, rfl⟩

/-- The counted opcode jumps to its handler. -/
theorem tokenNamed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (table : Mapped coreAMD64EvalDispatchBase coreAMD64EvalDispatch m)
    (read : UserSpan p.readable coreAMD64EvalDispatchBase 432)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (code : r 6 = word op) (named : Named op)
    (counted : readLE m (sp + 100#64) 4 = word count) (few : count ≤ 201)
    (enabled : readLE m (sp + 112#64) 4 = 4294967295#64) :
    CheckedArrives p ⟨evalEntry + 1008, r, f, m, fs⟩ (fun t =>
      t.pc = handler op ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 1840#64 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 6 = word op ∧ t.mem = m) := by
  by_cases mid : op ∈ [0x87, 0x88]
  · exact listed linked room table read top frame code mid counted few enabled
  · refine direct linked room table read top frame code ?_ counted few enabled
    simp only [List.mem_cons, List.not_mem_nil, or_false] at named mid ⊢
    omega

end BtcLean.Impl.ISA.X86.Interpreter
