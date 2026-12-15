import BtcLean.Impl.ISA.RV64.EngineWitnessClassifyReply

/-!
  # The RV64 error classifier's exact footprint

  Checked claims:
  * The negative answer leaves all 24 target bytes at zero.
  * Scratch and argument words spare the saved caller link.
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

/-- The classifier's actual response preserves the link, returns
false and leaves its target alone. -/
structure ClassAnswer (scratch : Memory) (q p : State) : Prop where
  /-- The reached arguments select the response. -/
  reply : classReply scratch q = some p
  /-- The negative return goes to the real link with caller registers. -/
  site : p.pc = q.regs 1 ∧ p.regs 2 = checkSigSP ∧ p.regs 27 = 0x6000 ∧ p.regs 10 = 0
  /-- Both interface pairs occupy the caller's argument slots. -/
  spills : readLE p.mem (checkSigSP + 8) 8 = q.regs 10 ∧
    readLE p.mem (checkSigSP + 16) 8 = q.regs 11 ∧
    readLE p.mem (checkSigSP + 24) 8 = q.regs 12 ∧
    readLE p.mem (checkSigSP + 32) 8 = q.regs 13
  /-- The lower scratch, caller link slot and argument slots are writable. -/
  write : Span permissions.writable 0x7000 (issueScratch + 40)
  /-- The saved link survives the service. -/
  link : readLE p.mem checkSigSP 8 = readLE q.mem checkSigSP 8
  /-- All writes lie below the end of the argument slots. -/
  frame : Framed q.mem p.mem 0x7000 (issueScratch + 40)
  /-- The script-error target is still zero. -/
  zero : Span (fun x => p.mem x = 0) issuePtr 24

variable {q p : State} {scratch : Memory}

private theorem classRead (call : ClassifyCall v q) (scratch : Memory)
    {x : Word} {n : Nat} (low : DisjointRead 0x7000 issueScratch x n)
    (high : DisjointRead (checkSigSP + 8) 32 x n) :
    readLE (issueStack scratch (classArgs q)) x n = readLE q.mem x n := by
  have h := fun (j : Nat) (hj : j + 8 ≤ 32) => high.storeField j 8 hj
  have one : DisjointRead (checkSigSP + 8) 8 x n := h 0 (by decide)
  have two : DisjointRead (checkSigSP + 16) 8 x n := h 8 (by decide)
  have three : DisjointRead (checkSigSP + 24) 8 x n := h 16 (by decide)
  have four : DisjointRead (checkSigSP + 32) 8 x n := h 24 (by decide)
  rw [issueStack_frame _ _ _ _ low, classArgs, call.site.2.2.1,
    four.read_store, three.read_store, two.read_store, one.read_store]

/-- All four spilled words are actual arguments. The negative
classification preserves the caller and every target byte. -/
theorem ClassifyCall.serve (call : ClassifyCall v q) (scratch : Memory) :
    ∃ p, ClassAnswer scratch q p := by
  have framed : Framed q.mem (issueStack scratch (classArgs q)) 0x7000 (issueScratch + 40) :=
    fun _ _ gap => classRead call scratch
      (fun j hj => (Nat.le_add_right _ 40).trans (gap j hj))
      (gap.storeField (issueScratch + 8) 32 (by decide))
  refine ⟨resume q 0 (issueStack scratch (classArgs q)), call.reply scratch,
    ⟨rfl, call.site.2.2.1, call.site.2.2.2, rfl⟩,
    ?_, writable (by decide) (by decide), ?_, ?_, ?_⟩
  · simp only [resume]
    exact call.spills scratch
  · simp only [resume]
    exact classRead call scratch (x := checkSigSP) (n := 8)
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

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
