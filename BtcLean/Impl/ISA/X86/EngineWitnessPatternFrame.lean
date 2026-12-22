import BtcLean.Impl.ISA.X86.EngineWitnessPatternAllocate

/-!
  # The encoding request and the live removal frame

  Checked claims:
  * All saved arguments and links are readable at the actual allocation.
  * The signature bytes in memory include the final method byte and
    the saved program remains the selected locking script.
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

variable {x j l k : State}

/-- The allocator receives a stack containing the actual source
slice, both intervening links and the original locking program. -/
structure PatternSaved (signature : Script.Token) (j k : State) : Prop where
  /-- The stack guard stays available to the service. -/
  guard : readLE k.mem (0x6000 + 16) 8 = 0x7000
  /-- The chosen branch supplied its own return address. -/
  link : readLE k.mem patternAllocSP 8 = patternLink signature.data.length
  /-- The encoder saved the exact capacity it requested. -/
  cap : readLE k.mem (patternAllocSP + 56) 8 = k.regs 1
  /-- The encoder saved its caller's frame pointer. -/
  encoder : readLE k.mem (patternAllocSP + 88) 8 = patternSP + 56
  /-- The encoder returns to the removal helper at +48. -/
  first : readLE k.mem patternSP 8 = btcdAMD64RemoveSignatureBase + 48
  /-- The source pointer is available for the later memmove call. -/
  ptr : readLE k.mem (patternAllocSP + 104) 8 = j.regs 7
  /-- The saved count is the entire original signature length. -/
  length : readLE k.mem (patternAllocSP + 112) 8 = j.regs 6
  /-- Each source byte is still at that pointer. -/
  source : ParserSlice k.mem (j.regs 7) (j.regs 6) signature.data
  /-- removeSignature saved the base verifier's BP. -/
  helper : readLE k.mem (patternSP + 56) 8 = removalSP + 160
  /-- The next outer link is the actual +69 return address. -/
  second : readLE k.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 69
  /-- The caller kept the original 25-byte slice for findAndDelete. -/
  program : SliceAt k.mem (patternSP + 72) 0x9000 25 25

/-- Both sets of saves preserve the original bytes while the
allocator receives the link selected by the full signature length. -/
theorem PatternAllocation.savedWith (request : PatternAllocation signature l k)
    (start : PatternEntry j l) (invoke : RemovalEntry r x j)
    (reads : RemovalInputs out j h signature)
    (away : DisjointRead patternAllocSP 200 (out.regs 7) signature.data.length) :
    PatternSaved signature j k := by
  obtain ⟨first, saved, outer, script, _, guard⟩ := start.saved invoke reads
  have frame := request.frame
  refine ⟨(frame _ _ (separate (by decide) (by decide) (by decide))).trans guard,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans saved,
    (frame _ _ (separate (by decide) (by decide) (by decide))).trans outer, ?_⟩
  case refine_7 =>
    have full := reads.full
    have gap : DisjointRead patternAllocSP 200 (j.regs 7) signature.data.length := by
      rw [reads.original.1]
      exact away
    exact ⟨full.1, full.2.1, fun n hn => ((request.both start).byte gap hn).trans
      (full.2.2.1 n hn), full.2.2.2⟩
  case refine_8 =>
    exact ⟨(frame _ _ (separate (by decide) (by decide) (by decide))).trans script.1,
      (frame _ _ (separate (by decide) (by decide) (by decide))).trans script.2.1,
      (frame _ _ (separate (by decide) (by decide) (by decide))).trans script.2.2⟩
  all_goals
    rw [request.mem]
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [patternRequest, patternSaved, DisjointRead.read_store, readLE_store64, first,
        start.stack.2.1, start.args.1, start.args.2.1, request.args.2.2,
        patternCapacity_eq reads.full.2.2.2.2]

/-- The original clear-flag caller supplies the same frame separation. -/
theorem PatternAllocation.saved (request : PatternAllocation signature l k)
    (start : PatternEntry j l) (invoke : RemovalEntry r x j)
    (reads : RemovalInputs out j h signature)
    (entry : ParserEntry m body i sig h signature key s v out)
    (unlock : PushSequence sig [signature, key]) : PatternSaved signature j k :=
  request.savedWith start invoke reads
    (entry.separatedAt unlock (separate (by decide) (by decide) (by decide))).2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
