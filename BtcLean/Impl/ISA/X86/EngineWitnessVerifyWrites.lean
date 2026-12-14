import BtcLean.Impl.ISA.X86.EngineWitnessEqualDecision

/-!
  # Scratch and heap writes on x86-64 verification failure

  Checked claims:
  * Both runtime models allow arbitrary scratch between the Go
    guard and the callee's incoming stack pointer.
  * The caller uses only the next 72 bytes for its temporary
    link, argument spills and local error. The engine and all
    saved caller fields are outside these writes.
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


open BtcLean.Impl.ISA.RV64.EngineWitness (prior Before)

variable {heap next : Memory} {a : Word} {n : Nat}

/-- The verification helper makes both runtime calls at this SP. -/
def verifySlot : Word := equalFrame + 328

/-- Scratch occupies the lower stack, followed by the runtime
return slot and the helper's 64-byte local frame. -/
def verifySpan : Nat := shaScratch verifySlot + 72

/-- These are the only regions that may be changed while returning
the mismatch interface to the dispatcher. -/
def VerifyWrites (m heap : Memory) : Prop :=
  ∀ a n, DisjointRead 0x7000 verifySpan a n →
    DisjointRead (window 5) 24 a n → DisjointRead (window 6) 21 a n →
    readLE heap a n = readLE m a n

/-- Consecutive calls share the same scratch and result buffers. -/
theorem VerifyWrites.trans (before : VerifyWrites m heap) (after : VerifyWrites heap next) :
    VerifyWrites m next := fun a n g p q => (after a n g p q).trans (before a n g p q)

/-- The response may replace every scratch byte below the link
in addition to the specified caller-relative stores. -/
theorem verifyScratch (scratch : Memory) (frame : Framed m heap verifySlot 72) :
    Framed m (clobber heap scratch verifySlot) 0x7000 verifySpan := by
  intro x k safe
  have low : DisjointRead 0x7000 (shaScratch verifySlot) x k :=
    fun j hj => (Nat.le_add_right _ 72).trans (safe j hj)
  exact (clobber_frame _ _ _ _ _ low).trans
    (frame _ _ (safe.storeField (shaScratch verifySlot) 72 (by decide)))

/-- The saved words at and above the frame pointer survive the
string allocation and the boxed error. -/
theorem VerifyWrites.saved (writes : VerifyWrites m heap) (words : VerifySaved m) :
    VerifySaved heap := by
  obtain ⟨b, c, d, e, f, g⟩ := words
  refine ⟨Eq.trans ?_ b, Eq.trans ?_ c, Eq.trans ?_ d, Eq.trans ?_ e, Eq.trans ?_ f,
    Eq.trans ?_ g⟩
  all_goals apply writes
  all_goals exact separate (by decide) (by decide) (by decide)

/-- The caller's protected original inputs and images stay live
outside the reserved stack and the two result buffers. -/
theorem VerifyWrites.kept (writes : VerifyWrites m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  have box : Allocated permissions live old (window 5) 24 :=
    EngineWitness.allocate (fun _ h => lt_of_lt_of_le h.1 (by decide)) (by decide) (by decide)
  have msg : Allocated permissions live old (window 6) 21 :=
    EngineWitness.allocate (fun _ h => lt_of_lt_of_le h.1 (by decide)) (by decide) (by decide)
  intro x k held gap
  exact writes _ _ (outside (by decide) (by decide) held gap) (box.apart held) (msg.apart held)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
