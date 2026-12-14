import BtcLean.Impl.ISA.X86.EngineWitnessHashUpper

/-!
  # The surrounding frames through the x86-64 hash return

  Checked claims:
  * Reads above the private frame and below the digest allocation
    agree from the newobject request through both checked returns.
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

open BtcLean.Impl.ISA.Scan (Framed)
variable {u s back t w mid ret : State} {heap : Memory}

/-- Both service ABI clauses preserve every read above the
scratch and receiver, including the handler and its callers. -/
theorem DigestKept.service (kept : Keeps (fun a => writeSize ≤ (a - 0x7000).toNat) m heap) :
    DigestKept m heap := by
  intro a n span gap
  apply kept.read
  exact ⟨span.1, fun j hj => (show writeSize ≤ hashScratch by decide).trans (gap j hj)⟩

/-- From the allocator request through Write entry, all the
surrounding stack and engine reads remain intact. -/
theorem WriteAt.upper (start : ShaAt m i sig h signature key u)
    (call : WriteAt m sig signature key u back t w) :
    ∃ arg alloc, RequestAt m i sig h signature key arg alloc ∧ DigestKept alloc.mem w.mem := by
  obtain ⟨first, wrapped, sha⟩ := start.1
  obtain ⟨arg, alloc, req, linked⟩ := wrapped.1
  have whole := linked.upper.trans sha.upper
  have returned := whole.trans (.stack call.1.1.1.effect (by decide) (by decide))
  exact ⟨arg, alloc, req, (returned.trans call.1.2.1.upper).trans
    (.stack call.2.1.effect (by decide) (by decide))⟩

/-- The two RIPEMD responses, initialization of the output
slice and checked return transfers preserve the handler's slots. -/
theorem AfterHash.upper
    (write : AfterWrite m sig signature key u w v)
    (enter : SumAt m sig signature key u v s)
    (sum : AfterSum m sig signature key u s out)
    (left : AfterRipemd m sig signature key u out mid)
    (right : AfterHash m sig signature key u mid ret) : DigestKept w.mem ret.mem := by
  have first := DigestKept.service write.abi.2.2.2.2.2.2.2
  have second := (first.trans (.stack enter.1.effect (by decide) (by decide))).trans
    (.service sum.abi.2.2.2.2.2.2.2)
  rw [right.memory, throughTemp, left.memory]
  exact ((second.trans (.stack (digestTransfer_framed _ _ _) (by decide) (by decide))).trans
    (.stack (digestTransfer_framed _ _ _) (by decide) (by decide))).trans
    (.stack (digestTransfer_framed _ _ _) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
