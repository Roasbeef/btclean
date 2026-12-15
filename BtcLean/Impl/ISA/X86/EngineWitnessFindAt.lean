import BtcLean.Impl.ISA.X86.EngineWitnessFindView

/-!
  # The initial x86-64 deletion cursor

  Checked claims:
  * The instructions at the allocator return clear both cursors,
    output length and change flag, and reload the allocated capacity.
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

/-- At the top of each iteration CX is the reader cursor, DX is the
last cut and SI bytes have been emitted to the separate result buffer. -/
structure FindAt (h bytes : List UInt8) (idx cut : Nat) (output : List UInt8)
    (changed : Bool) (s : State) : Prop where
  /-- The script, push, saved slots and code remain available. -/
  view : FindView h bytes s.mem
  /-- The next block checks the two cursors. -/
  pc : s.pc = btcdAMD64FindAndDeleteBase + 153
  /-- The deletion frame, goroutine and zero vector remain live. -/
  caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- The loop registers contain the measured destination and progress. -/
  args : s.regs 1 = word idx ∧ s.regs 2 = word cut ∧ s.regs 3 = 25 ∧
    s.regs 6 = word output.length ∧ s.regs 7 = (if changed then 1 else 0) ∧
    s.regs 0 = deletedPtr
  /-- Only token boundaries can become reader positions. -/
  cursor : idx ∈ [0, 1, 2, 23, 24, 25]
  /-- The retained data fits before the unconsumed interval. -/
  room : output.length ≤ cut ∧ cut ≤ idx
  /-- The exact retained bytes occupy the output prefix. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletedPtr + word i) = output[i].toBitVec

/-- Resuming after the linked allocator establishes the first iteration
with both positions zero, an empty output and the original 25-byte bound. -/
theorem FindRequest.start (ask : FindRequest z3 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) scratch a b)
    (view : FindView h bytes b.mem) :
    ∃ s, CheckedTrace permissions b s ∧ s.mem = b.mem ∧ FindAt h bytes 0 0 [] false s := by
  obtain ⟨_, sp, bp, thread, _, lo, hi, _⟩ := answer.caller
  rw [ask.caller.1] at sp
  obtain ⟨_, frame, go, _, zero, high⟩ := ask.caller
  have image := view.code.code 3 rfl
  have run : CheckedArrives permissions
      ⟨btcdAMD64FindAndDeleteBase + 101, b.regs, b.flags, b.mem, b.fsBase⟩
      (fun s => s.mem = b.mem ∧ FindAt h bytes 0 0 [] false s) := by
    have mapped := image.1
    have ex := image.2.1
    x86_block mapped
    have zeroAdd (v : Word) : 0 + v = v := BitVec.zero_add v
    simp only [sp, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨readable (by decide), by dsimp only; decide, _, .refl, rfl, view, rfl,
      ⟨sp, bp.trans frame, thread.trans go, lo.trans zero, hi.trans high⟩,
      ⟨rfl, rfl, view.slots.2.2.2.2.2.1, rfl, rfl, answer.result⟩, by simp, by decide, by simp⟩
  rw [← answer.pc] at run
  obtain ⟨_, s, trace, mem, atStart⟩ := run
  exact ⟨s, trace, mem, atStart⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
