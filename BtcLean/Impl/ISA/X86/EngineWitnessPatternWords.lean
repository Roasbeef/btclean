import BtcLean.Impl.ISA.X86.EngineWitnessPatternCopy

/-!
  # Live stack words after copying the signature push

  Checked claims:
  * The saved pointer and both sizes agree with the encoded signature.
  * The caller's other stack words and the original images survive.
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

/-- The bounded runtime move leaves earlier live storage unchanged. -/
theorem PatternCopy.kept (copy : PatternCopy signature.data dest z1)
    (move : PatternMove signature j o dest) (limit : signature.data.length ≤ 520) :
    Core.Heap.Preserved live old 296 dest.mem z1.mem := by
  have storage : Storage live permissions.readable patternPtr 523 :=
    ⟨by decide, (readable (by decide)).mono (fun _ h => h.2),
      interval (by decide) (fun _ lo _ alive =>
        Nat.not_lt_of_le ((show 0x4000000 ≤ patternPtr.toNat by decide).trans lo) alive.1)⟩
  exact fun _ _ held _ => copy.bounded move limit _ _ (storage.apart held).flip

/-- The move preserves all three saved result words from the real call. -/
theorem PatternCopy.words (copy : PatternCopy signature.data dest z1)
    (move : PatternMove signature j o dest) (limit : signature.data.length ≤ 520) :
    readLE z1.mem (patternAllocSP + 80) 8 = patternPtr ∧
    readLE z1.mem (patternAllocSP + 64) 8 = word (Script.pushEncoding signature.data).length ∧
    readLE z1.mem (patternAllocSP + 72) 8 = word (Script.pushEncoding signature.data).length := by
  have frame := copy.bounded move limit
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [frame _ _ (separate (by decide) (by decide) (by decide))]
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [move.mem, patternResults, DisjointRead.read_store, readLE_store64]

/-- The allocator and the ensuing writes preserve every word from
the saved encoder BP through the caller's payload slots. -/
theorem PatternCopy.saved (copy : PatternCopy signature.data dest z1)
    (move : PatternMove signature j o dest) (fill : PatternHeader signature g o)
    (request : PatternAllocation signature l k)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) (limit : signature.data.length ≤ 520)
    (addr : Word) (low : patternAllocSP.toNat + 88 ≤ addr.toNat)
    (high : addr.toNat + 8 ≤ patternPtr.toNat) :
    readLE z1.mem addr 8 = readLE k.mem addr 8 := by
  have upper := high.trans (Nat.le_of_lt patternPtr.isLt)
  rw [copy.bounded move limit _ _ (separate (by decide) upper (.inr high)),
    move.frame _ _ (separate (by decide) upper (.inl low))]
  exact (fill.keep request answer limit).read (bufferCaller (by decide) (by omega) high)

/-- Every outward read protected by the original memory layout still
has its entry value after the encoder allocation, stores and move. -/
theorem PatternCopy.original (copy : PatternCopy signature.data dest z1)
    (move : PatternMove signature j o dest) (fill : PatternHeader signature g o)
    (request : PatternAllocation signature l k) (start : PatternEntry j l)
    (answer : BufferGrant patternAllocSP patternPtr (patternLink signature.data.length)
      scratch k g) (limit : signature.data.length ≤ 520) :
    Core.Heap.Preserved live old 296 j.mem z1.mem := by
  have first : Core.Heap.Preserved live old 296 j.mem k.mem :=
    fun _ _ held gap => request.both start _ _ (outside (by decide) (by decide) held gap)
  have middle := bufferExternal (by decide) (by decide) (by decide)
    (fill.keep request answer limit)
  have last : Core.Heap.Preserved live old 296 o.mem dest.mem :=
    fun _ _ held gap => move.frame _ _ (outside (by decide) (by decide) held gap)
  exact ((first.trans middle).trans last).trans (copy.kept move limit)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
