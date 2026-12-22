import BtcLean.Impl.ISA.X86.EngineWitnessPatternMove

/-!
  # The original signature across the pattern allocation

  Checked claims:
  * The payload lies in the selected unlocking script and survives
    both the allocator's scratch and the checked writer stores.
  * The original caller fields still lie above all the new pushes.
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

/-- Every selected signature byte is in the scriptSig arena, out of
reach of both the allocator scratch and the newly allocated buffer. -/
theorem RemovalInputs.originWith {off : Nat}
    (reads : RemovalInputs t j h signature)
    (address : t.regs 7 = 0xc000 + word off)
    (fits : off + signature.data.length ≤ 1050) :
    Span (bufferKeep patternAllocSP patternPtr) (j.regs 7) signature.data.length ∧
      DisjointRead patternAllocSP 88 (j.regs 7) signature.data.length := by
  rw [reads.original.1, address]
  have region : Span (bufferKeep patternAllocSP patternPtr) 0xc000 1050 :=
    bufferCaller (by decide) (by decide) (by decide)
  have gap : DisjointRead patternAllocSP 88 0xc000 1050 :=
    separate (by decide) (by decide) (by decide)
  exact ⟨region.field off _ fits,
    gap.field off _ fits⟩

/-- The clear-flag entry places the signature inside the same original unlocking script. -/
theorem RemovalInputs.origin
    (reads : RemovalInputs t j h signature)
    (entry : ParserEntry m body i sig h signature key s v t)
    (unlock : PushSequence sig [signature, key]) :
    Span (bufferKeep patternAllocSP patternPtr) (j.regs 7) signature.data.length ∧
      DisjointRead patternAllocSP 88 (j.regs 7) signature.data.length := by
  obtain ⟨_, _, _, _, _, _, _, _, sb, _⟩ := entry.path.2.1
  obtain ⟨_, popped, _⟩ := entry.context.call.path
  obtain ⟨_, _, _, p, _⟩ := entry.context.call.words
  obtain ⟨si, ptr, bound⟩ := popped.first.source entry.sigBytes.2.2.2.1
  exact reads.originWith (by rw [sb, p, ptr]) (bound.trans unlock.pairLength)

/-- The allocated capacity contains the entire header. This preserves
every range protected by the allocation request through the writer. -/
theorem PatternHeader.keep (fill : PatternHeader signature g o)
    (request : PatternAllocation signature l k)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) (limit : signature.data.length ≤ 520) :
    Keeps (bufferKeep patternAllocSP patternPtr) k.mem o.mem := by
  have fit : 0 + (signatureHeader signature.data).length ≤ (k.regs 1).toNat := by
    rw [(request.size limit).1, signaturePush limit, List.length_append]
    omega
  intro a held
  have span : Span (bufferKeep patternAllocSP patternPtr) a 1 := by
    refine ⟨a.isLt, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa [word]
  have gap : DisjointRead patternPtr (signatureHeader signature.data).length a 1 := by
    simpa using (answer.fresh.apart span).storeField 0 _ fit
  have same := fill.frame.byte gap (show 0 < 1 by decide)
  rw [show a + word 0 = a from BitVec.add_zero _] at same
  exact same.trans (answer.keeps _ held)

/-- The encoder still has the saved source pointer after its header stores. -/
theorem PatternHeader.invoke (fill : PatternHeader signature g o)
    (request : PatternAllocation signature l k) (saved : PatternSaved signature j k)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) : ∃ dest, PatternMove signature j o dest := by
  have keep := fill.keep request answer saved.source.2.2.2.2
  exact fill.move ((keep.read (bufferCaller (by decide) (by decide) (by decide))).trans saved.ptr)
    saved.source.2.2.2.2

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
