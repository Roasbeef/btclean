import BtcLean.Impl.ISA.X86.EngineWitnessClassifyReply

/-!
  # The x86-64 classifier response and frame

  Checked claims:
  * The negative result returns by the pushed link, which survives the response.
  * The two input interfaces occupy the exact four spill words.
  * The zeroed destination remains unchanged.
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

/-- The classifier's actual response preserves the link, returns
false and leaves its target alone. -/
structure ClassAnswer (scratch : Memory) (q p : State) : Prop where
  /-- The reached arguments select the response. -/
  reply : classReply scratch q = some p
  /-- The negative return goes to the real link with caller registers. -/
  site : p.pc = readLE q.mem (q.regs 4) 8 ∧ p.regs 4 = resultSP ∧
    p.regs 14 = 0x6000 ∧ p.regs 0 = 0
  /-- The external return preserves the Go calling convention. -/
  abi : p.regs 5 = q.regs 5 ∧ p.fsBase = q.fsBase ∧
    p.regs 46 = q.regs 46 ∧ p.regs 47 = q.regs 47
  /-- Both interface pairs occupy the caller's argument slots. -/
  spills : readLE p.mem (issueSP + 8) 8 = q.regs 0 ∧
    readLE p.mem (issueSP + 16) 8 = q.regs 3 ∧
    readLE p.mem (issueSP + 24) 8 = q.regs 1 ∧
    readLE p.mem (issueSP + 32) 8 = q.regs 7
  /-- The lower scratch, caller link slot and argument slots are writable. -/
  write : UserSpan permissions.writable 0x7000 (issueScratch + 40)
  /-- The saved link survives the service. -/
  link : readLE p.mem issueSP 8 = readLE q.mem issueSP 8
  /-- All writes lie below the end of the argument slots. -/
  frame : Framed q.mem p.mem 0x7000 (issueScratch + 40)
  /-- The script-error target is still zero. -/
  zero : Span (fun x => p.mem x = 0) issuePtr 24

private theorem classRead (call : ClassifyCall v q) (scratch : Memory)
    {x : Word} {n : Nat} (low : DisjointRead 0x7000 issueScratch x n)
    (high : DisjointRead (issueSP + 8) 32 x n) :
    readLE (clobber (classArgs q) scratch (q.regs 4)) x n = readLE q.mem x n := by
  have h := fun (j : Nat) (hj : j + 8 ≤ 32) => high.storeField j 8 hj
  have one : DisjointRead (issueSP + 8) 8 x n := h 0 (by decide)
  have two : DisjointRead (issueSP + 16) 8 x n := h 8 (by decide)
  have three : DisjointRead (issueSP + 24) 8 x n := h 16 (by decide)
  have four : DisjointRead (issueSP + 32) 8 x n := h 24 (by decide)
  rw [call.site.2.2.1, clobber_frame _ _ _ _ _ low, classArgs, call.site.2.2.1,
    four.read_store, three.read_store, two.read_store, one.read_store]

/-- All four spilled words are actual arguments. The negative
classification preserves the caller and every target byte. -/
theorem ClassifyCall.serve (call : ClassifyCall v q) (scratch : Memory) :
    ∃ p, ClassAnswer scratch q p := by
  have framed :
      Framed q.mem (clobber (classArgs q) scratch (q.regs 4)) 0x7000 (issueScratch + 40) :=
    fun _ _ gap => classRead call scratch
      (fun j hj => (Nat.le_add_right _ 40).trans (gap j hj))
      (gap.storeField (issueScratch + 8) 32 (by decide))
  refine ⟨resume q 0 (clobber (classArgs q) scratch (q.regs 4)), call.reply scratch,
    ⟨rfl, congrArg (· + 8) call.site.2.2.1, call.site.2.2.2, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩,
    ?_, writable (by decide) (by decide), ?_, ?_, ?_⟩
  · simp only [resume]
    exact call.spills scratch
  · simp only [resume]
    exact classRead call scratch (x := issueSP) (n := 8)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
  · simp only [resume]
    exact framed
  simp only [resume]
  have zero := call.target.2
  rw [call.args.2.2.2] at zero
  have gap : DisjointRead 0x7000 (issueScratch + 40) issuePtr 24 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨zero.1, fun j hj => (framed.byte gap hj).trans (zero.2 j hj)⟩

/-- Every protected range survives the classifier's return. -/
theorem ClassAnswer.kept (result : ClassAnswer scratch q p) :
    Core.Heap.Preserved live old 296 q.mem p.mem :=
  fun _ _ span gap => result.frame _ _ (outside (by decide) (by decide) span gap)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
