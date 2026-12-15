import BtcLean.Impl.ISA.X86.EngineWitnessPatternCode

/-!
  # Nonoverlapping byte buffers for signature removal

  Checked claims:
  * The earlier objects in the seventh heap window stay below these
    two fresh buffers. Both cover every permitted request size.
  * The protected region includes the caller's link, local stack,
    static data and all earlier allocations.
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

/-- The encoded pattern starts beyond the prior Boolean and error
target in the last heap window. -/
def patternPtr : Word := window 6 + 128

/-- The result is separate even from the largest possible pattern. -/
def deletedPtr : Word := window 6 + 1024

/-- Protect earlier allocations and caller memory, allowing lower
scratch up to the link and a new allocation starting at ptr. -/
def bufferKeep (sp ptr x : Word) : Prop :=
  x.toNat < ptr.toNat ∧ shaScratch sp ≤ (x - 0x7000).toNat

/-- The two candidate buffers are distinct, naturally aligned and
disjoint from the previous 24-byte target and every caller frame. -/
theorem bufferBounds :
    issuePtr.toNat + 24 ≤ patternPtr.toNat ∧
    patternPtr.toNat + 523 ≤ deletedPtr.toNat ∧
    deletedPtr.toNat + 25 ≤ 0x4070000 ∧
    patternPtr.toNat % 8 = 0 ∧ deletedPtr.toNat % 8 = 0 :=
  by decide

/-- Every admitted capacity fits a fresh, readable and writable byte
range separated from the link and all protected caller objects. -/
theorem bufferSpace (frame : sp.toNat + 296 ≤ 0x9000)
    (choice : ptr = patternPtr ∧ n ≤ 523 ∨ ptr = deletedPtr ∧ n ≤ 25) :
    Allocated permissions (bufferKeep sp ptr) sp ptr n := by
  have layout : 0x4000000 ≤ ptr.toNat ∧ ptr.toNat + n ≤ 0x4070000 ∧ ptr.toNat % 8 = 0 := by
    obtain ⟨_, gap, last, a, b⟩ := bufferBounds
    rcases choice with ⟨rfl, size⟩ | ⟨rfl, size⟩
    · exact ⟨by decide, by omega, a⟩
    exact ⟨by decide, by omega, b⟩
  obtain ⟨lo, hi, aligned⟩ := layout
  refine ⟨⟨?_, readable hi,
    interval (by omega) (fun _ low _ alive => Nat.not_lt_of_le low alive.1)⟩,
    interval (by omega) (fun _ low high =>
      ⟨by omega, .inr ⟨lo.trans low, high.trans_le hi⟩⟩), aligned,
    separate (by omega) (by omega) (.inr (by omega))⟩
  intro eq
  rw [eq] at lo
  contradiction

/-- Every caller read from the link to the first newly allocated
byte is protected across this service. -/
theorem bufferCaller {addr : Word} (floor : 0x7000 ≤ sp.toNat)
    (low : sp.toNat ≤ addr.toNat) (high : addr.toNat + n ≤ ptr.toNat) :
    Span (bufferKeep sp ptr) addr n := by
  have endAt : (0x7000 : Word).toNat + shaScratch sp = sp.toNat := by
    change 0x7000 + (sp.toNat - 0x7000) = sp.toNat
    omega
  have fit := high.trans (Nat.le_of_lt ptr.isLt)
  have gap : DisjointRead 0x7000 (shaScratch sp) addr n :=
    separate (endAt.le.trans (Nat.le_of_lt sp.isLt)) fit (.inl (endAt.le.trans low))
  have first : Span (fun x : Word => x.toNat < ptr.toNat) addr n :=
    interval fit (fun _ _ hi => hi.trans_le high)
  exact ⟨first.1, fun i hi => ⟨first.2 i hi, gap i hi⟩⟩

/-- The allocator may clobber its stack below the caller link.
It leaves the existing program, images and transaction bytes intact. -/
theorem bufferExternal (floor : 0x7000 ≤ sp.toNat) (upper : sp.toNat ≤ old.toNat)
    (base : 0x4000000 ≤ ptr.toNat) (keep : Keeps (bufferKeep sp ptr) m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n span gap
  refine keep.read ⟨span.1, fun i hi => ⟨(span.2 i hi).1.trans_le base, ?_⟩⟩
  apply outside (b := 0x7000) (k := shaScratch sp) ?_ ?_ span gap i hi
  · decide
  change 0x7000 + (sp.toNat - 0x7000) ≤ old.toNat + 296
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
