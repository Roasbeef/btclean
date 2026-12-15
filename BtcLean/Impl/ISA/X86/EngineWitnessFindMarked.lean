import BtcLean.Impl.ISA.X86.EngineWitnessFindInvoke

/-!
  # Retained bytes at the x86-64 opcode reader

  Checked claims:
  * The measured scan locals, original arguments and result
    prefix survive the reader call and both of its stack saves.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

/-- The six fields used after the checked reader call occupy their
original positions relative to the restored stack pointer. -/
def FindLocals (idx len : Nat) (changed : Bool) (m : Memory) : Prop :=
  readLE m (findSP + 55) 1 = (if changed then 1 else 0) ∧
  readLE m (findSP + 56) 8 = word len ∧ readLE m (findSP + 64) 8 = 25 ∧
  readLE m (findSP + 72) 8 = word idx ∧
  readLE m (findSP + 96) 8 = word (25 - idx) ∧ readLE m (findSP + 104) 8 = deletedPtr

/-- The link and the two helper stores precede the lowest spill. -/
theorem FindLocals.keep (before : FindLocals idx n changed m)
    (frame : Framed m heap (findSP - 8) 24) : FindLocals idx n changed heap := by
  unfold Framed at frame
  unfold FindLocals
  simp (disch := exact separate (by decide) (by decide) (by decide)) only [frame]
  exact before

/-- At the reader call, the checked comparisons have selected the
next boundary and stored the current deletion flag and output. -/
structure FindMarked (h bytes : List UInt8) (idx : Nat) (output : List UInt8)
    (changed : Bool) (s : State) : Prop where
  /-- The original script, push, caller and images remain available. -/
  view : FindView h bytes s.mem
  /-- The next instructions set up the reader. -/
  pc : s.pc = btcdAMD64FindAndDeleteBase + 506
  /-- The scan frame and goroutine are active. -/
  caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- BX and DI hold the original script length and current cursor. -/
  args : s.regs 3 = 25 ∧ s.regs 7 = word idx
  /-- The caller can recover the complete loop state. -/
  saved : FindLocals idx output.length changed s.mem
  /-- The cursor is a token boundary or the end of the script. -/
  cursor : idx ∈ [0, 1, 2, 23, 24, 25]
  /-- The output never extends beyond the consumed bytes. -/
  room : output.length ≤ idx
  /-- The fresh buffer holds exactly the emitted prefix. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletedPtr + word i) = output[i].toBitVec

/-- The original invocation restores the retained prefix, saved
cursor, deletion flag and all protected inputs. -/
theorem FindMarked.invoke (mark : FindMarked h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      FindView h bytes t.mem ∧ FindLocals idx output.length changed t.mem ∧
      (∀ i (hi : i < output.length), t.mem (deletedPtr + word i) = output[i].toBitVec) ∧
      t.pc = btcdAMD64FindAndDeleteBase + 527 ∧ t.regs 0 = opEndValue idx ∧
      t.regs 4 = findSP + 8 ∧ t.regs 5 = findSP + 120 ∧ t.regs 14 = 0x6000 ∧
      t.regs 46 = 0 ∧ t.regs 47 = 0 := by
  obtain ⟨u, t, reply⟩ := mark.view.invoke mark.cursor mark.pc mark.caller mark.args
  obtain ⟨pre, v, steps, _, ret, eq⟩ := reply.ret
  subst v
  have frame : FindFrame s.mem t.mem := FindFrame.locals fun a n gap =>
    reply.frame a n (by simpa using gap.storeField 0 24 (by decide))
  refine ⟨t, reply.trace.trans (steps.tail ret), frame, mark.view.after frame,
    mark.saved.keep reply.frame, ?_, reply.pc, reply.value, reply.caller⟩
  intro i hi
  have bound : idx ≤ 25 := by have := mark.cursor; simp at this; omega
  exact (reply.frame.byte (separate (by decide) (by decide) (by decide))
    (hi.trans_le (mark.room.trans bound))).trans (mark.stored i hi)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
