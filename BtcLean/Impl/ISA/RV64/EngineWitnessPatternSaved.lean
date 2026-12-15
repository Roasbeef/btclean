import BtcLean.Impl.ISA.RV64.ExecutePatternReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessPatternCopy

/-!
  # The caller words above the RV64 encoder

  Checked claims:
  * The saved pointer, count and capacity survive the payload move.
  * Both links and all three saved locking-script words survive the
    nested calls for every choice of allocator scratch.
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

/-- After the request, only the reserved buffer, stack below the
encoder and three saved result words can change. -/
theorem PatternCopy.saved (copy : PatternCopy bytes w y)
    (alloc : PatternAllocation scratch bytes l u) (fill : PatternFilled j bytes u v)
    (move : PatternMove j bytes v w) {a : Word}
    (low : patternSP.toNat ≤ a.toNat) (high : a.toNat + 8 ≤ patternPtr.toNat)
    (first : DisjointRead (patternSP + 64) 24 a 8) :
    readLE y.mem a 8 = readLE l.mem a 8 := by
  have result := move.mem
  have new : DisjointRead patternPtr 523 a 8 :=
    separate (by decide) (high.trans (by decide)) (.inr high)
  have header : DisjointRead patternPtr 3 a 8 :=
    separate (by decide) (high.trans (by decide)) (.inr high)
  rw [copy.bounded move fill.limit _ _ new, result, patternResult,
    show patternSP + 80 = patternSP + 64 + 16 by decide,
    show patternSP + 72 = patternSP + 64 + 8 by decide]
  have field : DisjointRead (patternSP + 64) 8 a 8 := first.storeField 0 8 (by decide)
  erw [field.read_store, (first.storeField 8 8 (by decide)).read_store,
    (first.storeField 16 8 (by decide)).read_store, fill.mem,
    patternHeader_bound fill.limit _ _ header]
  exact alloc.caller.2.2.2.read (bufferCaller (by decide) low high)

/-- The saved output registers read back the original allocation
and the exact encoded length, also used as capacity. -/
theorem PatternCopy.words (copy : PatternCopy bytes w y)
    (fill : PatternFilled j bytes u v) (move : PatternMove j bytes v w) :
    readLE y.mem (patternSP + 80) 8 = patternPtr ∧
    readLE y.mem (patternSP + 64) 8 = word (Script.pushEncoding bytes).length ∧
    readLE y.mem (patternSP + 72) 8 = word (Script.pushEncoding bytes).length := by
  have frame := copy.bounded move fill.limit
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [frame _ _ (separate (by decide) (by decide) (by decide)), move.mem, patternResult]
  · rw [DisjointRead.read_store, DisjointRead.read_store, Scan.read_eight] <;>
      exact separate (by decide) (by decide) (by decide)
  · exact Scan.read_eight _ _ _
  · rw [DisjointRead.read_store, Scan.read_eight]
    exact separate (by decide) (by decide) (by decide)

/-- The returned pattern cannot disturb any earlier static read. -/
theorem PatternCopy.kept (copy : PatternCopy bytes w y) (move : PatternMove j bytes v w)
    (limit : bytes.length ≤ 520) : Core.Heap.Preserved live old 296 w.mem y.mem :=
  patternPreserves (copy.bounded move limit) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
