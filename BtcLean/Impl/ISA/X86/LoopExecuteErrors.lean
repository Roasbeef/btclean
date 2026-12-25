import BtcLean.Impl.ISA.X86.LoopErrors
/-!
  # The errors of btcd's x86-64 executeOpcode

  executeOpcode refuses a disabled opcode, OP_VERIF and OP_VERNOTIF, one opcode
  too many and a push of more than 520 bytes. Each of the four blocks builds a
  script error and returns it.

  Checked claims:
  * Each block asks for its message and for the conversion with the correct
    arguments, and it returns the error.
  * A run from any of these blocks returns an error to the caller of
    executeOpcode and changes only what the caller lets it change.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (OpTable)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData amdData record word)

set_option maxRecDepth 32768

/-- The frame of executeOpcode and its argument slots. -/
abbrev executeLayout : Layout := ⟨72, 40⟩

/-- From offset `off` the method returns the script error in RAX. -/
def ExecuteEnds (off : Nat) : Prop :=
  ∀ {p : Permissions} {H : GoHeap} {sp g link : Word} {depth cost : Nat} {I : Word → Prop}
    {start first : Memory} {s : State},
    Linked p I start (btcdAMD64ExecuteOpcodeBase, btcdAMD64ExecuteOpcode) → Canonical p →
    link.toNat < 2 ^ 47 →
    Kept p H executeLayout sp g depth I start first [(72, 8, link)] cost s.mem →
    Runs (btcdAMD64ExecuteOpcodeBase + word off) sp g s →
    CheckedArrives p s fun u => Runs link (sp + word 80) g u ∧
      u.regs 0 = btcdAMD64ErrorITabBase ∧ u.mem = s.mem

/-- Decode the stores of an error block. -/
macro (name := executeFill) "execute_fill" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user deep h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 40 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 48 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  refine Kept.put user h linked 56 8 (of_decide_eq_true rfl) (by decide)
    (fun q => read_word _ _ q) fun _ h text => ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd]
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, _, _, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    rfl, rfl⟩))

/-- Decode a block that joins the name of the opcode to a message. -/
macro (name := executeAsk) "execute_ask" : tactic => `(tactic| (
  intro p H sp g link op depth cost I start first s linked user deep h run at_ name size
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd, at_]
  exact ⟨user.read name, user.read size, h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl,
    rfl, rfl, rfl, rfl⟩))

/-- Decode the return of an error. -/
macro (name := executeEnd) "execute_end" : tactic => `(tactic| (
  intro p H sp g link depth cost I start first s linked user canonical h run
  have ex := linked.1
  have text := linked.now h.frame
  dsimp only at text ex
  have back : readLE s.mem (sp + 72#64) 8 = link := h.holds (72, 8, link) (.head _)
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, Runs.stack run, BitVec.reduceAdd, back]
  exact ⟨h.get user 64 8 (by decide), h.get user 72 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩))

private theorem disabled_asks : AsksTwo btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    executeLayout 49 76 0xacd0d9 35 := by execute_ask

private theorem disabled_fills : Fills btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    executeLayout 76 112 40 := by execute_fill

private theorem disabled_ends : ExecuteEnds 112 := by execute_end

private theorem reserved_asks : AsksTwo btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    executeLayout 140 167 0xacd0fc 35 := by execute_ask

private theorem reserved_fills : Fills btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    executeLayout 167 203 40 := by execute_fill

private theorem reserved_ends : ExecuteEnds 203 := by execute_end

private theorem many_fills : Fills btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    executeLayout 265 312 40 := by execute_fill

private theorem many_ends : ExecuteEnds 312 := by execute_end

private theorem long_fills : Fills btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode
    executeLayout 641 688 40 := by execute_fill

private theorem long_ends : ExecuteEnds 688 := by execute_end

variable {p : Permissions} {lib : Library} {H : GoHeap} {a : StackArea} {g text : Word}
  {d fee off next last len : Nat} {I : Word → Prop} {s : State} {op : UInt8}

/-- The method returned an error to its caller. It wrote only to its argument
slots and to new memory. -/
def Refused (H : GoHeap) (a : StackArea) (g : Word) (fee : Nat) (m : Memory) (t : State) : Prop :=
  Runs (readLE m a.sp 8) (a.sp + 8) g t ∧ t.regs 0 ≠ 0 ∧
    GoSpent H a.sp [(a.sp + word 8, 40)] fee m t.mem

/-- The state of the method in one of its blocks. The memory is the one after
the stores before the block. -/
structure Refuses (p : Permissions) (lib : Library) (H : GoHeap) (a : StackArea) (g : Word)
    (d fee off : Nat) (I : Word → Prop) (s : State) : Prop where
  /-- Execution is at the block. -/
  run : Runs (btcdAMD64ExecuteOpcodeBase + word off) (a.sp - word 72) g s
  /-- The code of the method. -/
  linked : Linked p I s.mem (btcdAMD64ExecuteOpcodeBase, btcdAMD64ExecuteOpcode)
  /-- The code and the contracts for an error. -/
  code : ErrorCode p lib H d I s.mem
  /-- The permitted addresses are user addresses. -/
  user : Canonical p
  /-- The stack area and the inputs. -/
  frame : GoFrame p H a g I s.mem s.mem
  /-- The size of the area. -/
  area : 80 + d ≤ a.depth ∧ 48 ≤ a.top
  /-- The return address is canonical. -/
  canonical : (readLE s.mem a.sp 8).toNat < 2 ^ 47
  /-- The heap has room for the message and the error. -/
  room : fee ≤ H.room s.mem

private theorem Refuses.finish (h : Refuses p lib H a g d fee off I s) (ends : ExecuteEnds last)
    {t : State} {cost : Nat}
    (run : Runs (btcdAMD64ExecuteOpcodeBase + word last) (a.sp - word 72) g t)
    (k : Kept p H executeLayout (a.sp - word 72) g (a.depth - 72) I s.mem s.mem
      [(72, 8, readLE s.mem a.sp 8)] cost t.mem) (le : cost ≤ fee) :
    Served p lib (Refused H a g fee s.mem) t := by
  have deep := h.area.1
  refine .block (ends h.linked h.user h.canonical k run)
    fun u ⟨run, bad, same⟩ => .done ⟨?_, ?_, ?_⟩
  · rwa [show a.sp - word 72 + word 80 = a.sp + 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at run
  · rw [bad]
    decide
  · rw [same]
    exact (Kept.over (L := executeLayout) h.frame k (show 72 ≤ a.depth by omega)).wider
      (fun _ mem => mem) le

private theorem Refuses.fixed (h : Refuses p lib H a g d fee off I s)
    (fills : Fills btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode executeLayout off next 40)
    (ends : ExecuteEnds next) (canonical : (btcdAMD64ExecuteOpcodeBase + word next).toNat < 2 ^ 47)
    (enough : H.charge 24 ≤ fee) : Served p lib (Refused H a g fee s.mem) s := by
  have deep := h.area.1
  have room := h.room
  have k := Kept.under (L := executeLayout) (d := a.depth - 72) h.frame
    (show 72 + (a.depth - 72) ≤ a.depth by omega) h.area.2 (by decide)
  exact fail_fill h.code h.linked h.user fills canonical (by omega) (by decide) k h.run (by omega)
    fun t run k => h.finish ends run k (by omega)

private theorem Refuses.named (h : Refuses p lib H a g d fee off I s)
    (asks : AsksTwo btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode executeLayout off next text
      len)
    (fills : Fills btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode executeLayout next last 40)
    (ends : ExecuteEnds last) (known : InData amdData text (word len)) (short : len ≤ 40)
    (canonical : (btcdAMD64ExecuteOpcodeBase + word next).toNat < 2 ^ 47)
    (canonical' : (btcdAMD64ExecuteOpcodeBase + word last).toNat < 2 ^ 47)
    (at_ : s.regs 3 = record btcdAMD64OpcodesBase op)
    (table : OpTable p I btcdAMD64OpcodesBase s.mem)
    (enough : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee) :
    Served p lib (Refused H a g fee s.mem) s := by
  have deep := h.area.1
  have room := h.room
  have k := Kept.under (L := executeLayout) (d := a.depth - 72) h.frame
    (show 72 + (a.depth - 72) ≤ a.depth by omega) h.area.2 (by decide)
  exact fail_two h.code h.linked h.user asks fills known short canonical canonical' (by omega)
    (by decide) k h.run at_ table (fun n le => by have := enough n le; omega)
    fun n le t run k => h.finish ends run k (by have := enough n le; omega)

/-- One opcode too many. -/
theorem refuse_many (h : Refuses p lib H a g d fee 265 I s) (enough : H.charge 24 ≤ fee) :
    Served p lib (Refused H a g fee s.mem) s := h.fixed many_fills many_ends (by decide) enough

/-- A push that is too long. -/
theorem refuse_long (h : Refuses p lib H a g d fee 641 I s) (enough : H.charge 24 ≤ fee) :
    Served p lib (Refused H a g fee s.mem) s := h.fixed long_fills long_ends (by decide) enough

/-- A disabled opcode. -/
theorem refuse_disabled (h : Refuses p lib H a g d fee 49 I s)
    (at_ : s.regs 3 = record btcdAMD64OpcodesBase op)
    (table : OpTable p I btcdAMD64OpcodesBase s.mem)
    (enough : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee) :
    Served p lib (Refused H a g fee s.mem) s :=
  h.named disabled_asks disabled_fills disabled_ends (by unfold InData; decide +kernel) (by decide)
    (by decide) (by decide) at_ table enough

/-- OP_VERIF and OP_VERNOTIF. -/
theorem refuse_reserved (h : Refuses p lib H a g d fee 140 I s)
    (at_ : s.regs 3 = record btcdAMD64OpcodesBase op)
    (table : OpTable p I btcdAMD64OpcodesBase s.mem)
    (enough : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee) :
    Served p lib (Refused H a g fee s.mem) s :=
  h.named reserved_asks reserved_fills reserved_ends (by unfold InData; decide +kernel) (by decide)
    (by decide) (by decide) at_ table enough

end BtcLean.Impl.ISA.X86.Loop
