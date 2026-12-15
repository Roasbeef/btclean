import BtcLean.Impl.ISA.X86.EngineWitnessRemovalFrame
import BtcLean.Impl.ISA.X86.EngineWitnessRemovalUpper

/-!
  # The complete x86-64 script-removal call

  Checked claims:
  * The returned slice is the independent deletion result on the
    original script and full signature at method entry.
  * The original engine, saved receiver and links stay protected.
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

variable {len : Nat}

variable {link src : Word}

/-- The returned script and caller memory refer to the same removal
entry, initial cursor and two checked returns. -/
structure RemovalResult (h bytes : List UInt8) (j s t : State) : Prop where
  /-- The measured scan and both returns yield the selected bytes and flag. -/
  removed : Removed h bytes s t
  /-- The result agrees with independent deletion on the two input slices. -/
  code : ShaReply.argument t.mem (t.regs 0) (t.regs 3) =
    Script.findAndDelete (ShaReply.argument j.mem (j.regs 0) (j.regs 3))
      (Script.pushEncoding (ShaReply.argument j.mem (j.regs 7) (j.regs 6)))
  /-- The program, transaction and other protected memory survive. -/
  kept : Core.Heap.Preserved live old 296 j.mem t.mem
  /-- The active caller frame above argument scratch remains unchanged. -/
  upper : RemovalUpper j.mem t.mem
  /-- The checked handler still holds the dispatcher's return address. -/
  dispatch : readLE t.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543
  /-- The wrapper still returns to CHECKSIG. -/
  handler : readLE t.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331
  /-- The base verifier retains its original link. -/
  wrapper : readLE t.mem methodSP 8 = btcdAMD64SigVerifierVerifyBase + 61
  /-- The saved frame pointer still belongs to the wrapper. -/
  bp : readLE t.mem (removalSP + 160) 8 = methodSP + 24
  /-- The embedded verifier pointer still occupies the same saved word. -/
  receiver : readLE t.mem (removalSP + 176) 8 = readLE j.mem (removalSP + 176) 8

/-- Every pair of allocation replies yields the exact script selected
by the original inputs and retains the base method's caller. -/
theorem FindAt.finish (state : FindAt h signature.data 0 0 [] false s)
    (invoke : RemovalEntry r x j) (inputs : RemovalInputs out j h signature)
    (start : PatternEntry j l) (request : PatternAllocation signature l k)
    (grant : BufferGrant patternAllocSP patternPtr
      (patternLink signature.data.length) scratch k g)
    (header : PatternHeader signature g o) (move : PatternMove signature j o dest)
    (copy : PatternCopy signature.data dest z1) (result : PatternOutput j signature.data z1 z2)
    (find : PatternFind j h signature.data z2 z3) (ask : FindRequest z3 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) temp a b)
    (same : s.mem = b.mem) : ∃ t, RemovalResult h signature.data j s t := by
  obtain ⟨t, done⟩ := state.removed result find ask answer same
  have first := result.upper start request grant header move copy state.view.limit
  have upper := done.upper first find ask answer same
  have keep := find.kept.trans (ask.kept.trans
    (bufferExternal (by decide) (by decide) (by decide) answer.keeps))
  rw [← same] at keep
  refine ⟨t, done, done.program.trans (inputs.code state.view.size).symm,
    keep.trans done.frame.kept, upper, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [upper _ _ (by decide) (by decide)]
  · exact invoke.dispatch
  · exact invoke.handler
  · exact invoke.wrapper
  exact invoke.bp

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
