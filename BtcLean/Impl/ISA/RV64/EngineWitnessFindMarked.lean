import BtcLean.Impl.ISA.RV64.EngineWitnessOpEnd

/-!
  # The deletion loop's checked opcode reader call

  The loop enters the opcode reader after a length rejection or a
  comparison miss. Its saved cursor includes any earlier match.

  Checked claims:
  * The caller loads the script header and passes the actual cursor.
  * The two writes in scriptOpEnd leave the copied bytes and all
    local words needed after its return intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

/-- Locations saved by the loop for its comparison and opcode reader. -/
def FindLocals (idx len : Nat) (changed : Bool) (m : Memory) : Prop :=
  readLE m (findSP + 55) 1 = (if changed then 1 else 0) ∧
  readLE m (findSP + 56) 8 = word len ∧
  readLE m (findSP + 64) 8 = 25 ∧
  readLE m (findSP + 72) 8 = word idx ∧
  readLE m (findSP + 96) 8 = word (25 - idx) ∧
  readLE m (findSP + 104) 8 = deletionPtr

/-- The two saved words in the reader lie below the caller's loop locals. -/
theorem FindLocals.opEnd {q : Nat → Word}
    (before : FindLocals idx len changed m) :
    FindLocals idx len changed (opEndSaved m (findSP - 8) q) := by
  have frame : Framed m (opEndSaved m (findSP - 8) q) (findSP - 8) 24 := opEndOutput
  unfold Framed at frame
  unfold FindLocals
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact before

/-- The post-comparison cursor still delimits the next opcode.
The live output can never exceed the consumed input. -/
structure FindMarked (h bytes : List UInt8) (idx : Nat) (output : List UInt8)
    (changed : Bool) (s : State) : Prop where
  /-- The original operands and links remain intact. -/
  view : FindView h bytes s.mem
  /-- The next instructions set up the script reader call. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 312
  /-- The deletion frame remains current. -/
  caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000
  /-- The original script width and current cursor are live. -/
  args : s.regs 6 = 25 ∧ s.regs 7 = word idx
  /-- The resumed loop will reload these words. -/
  saved : FindLocals idx output.length changed s.mem
  /-- Only opcode boundaries reach this call. -/
  cursor : idx ∈ [0, 1, 2, 23, 24, 25]
  /-- No iteration has emitted more than it consumed. -/
  room : output.length ≤ idx
  /-- The emitted prefix is available in its fresh buffer. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletionPtr + word i) = output[i].toBitVec

/-- The checked call loads both original script words and uses
the actual cursor. The callee's checked return resumes at +324. -/
theorem FindMarked.invoke (mark : FindMarked h bytes idx output changed s) :
    ∃ u v, CheckedTrace permissions s u ∧ u.mem = s.mem ∧ OpEndResult idx u v := by
  have code := mark.view.code 4 rfl
  have run : CheckedArrives permissions
      ⟨btcdRV64FindAndDeleteBase + 312, s.regs, s.mem⟩ (fun u =>
        u.pc = btcdRV64ScriptOpEndBase ∧ u.regs 1 = btcdRV64FindAndDeleteBase + 324 ∧
        u.regs 2 = findSP ∧ u.regs 27 = 0x6000 ∧ u.regs 10 = 0x9000 ∧ u.regs 11 = 25 ∧
        u.regs 12 = 25 ∧ u.regs 13 = word idx ∧ u.mem = s.mem) := by
    have mapped := code.1
    have ex := code.2.1
    rv_block mapped
    rw [mark.caller.1, mark.view.slots.2.2.1, mark.view.slots.2.2.2.2.1]
    exact ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩, _,
      .refl, rfl, rfl, mark.caller.1, mark.caller.2, rfl, mark.args.1, rfl, mark.args.2, rfl⟩
  rw [← mark.pc] at run
  obtain ⟨u, path, pc, link, sp, thread, base, len, _, pos, mem⟩ := run
  have view : FindView h bytes u.mem := mem.symm ▸ mark.view
  obtain ⟨v, result⟩ := view.opEnd mark.cursor pc link ⟨sp, thread⟩ base len pos
  exact ⟨u, v, path, mem, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
