import BtcLean.Impl.ISA.RV64.EngineWitnessHashLinks

/-!
  # The RV64 hash handler slots after all three services

  Checked claims:
  * Each method response preserves reads outside its frame.
  * From the same selected caller, the SHA-256, Write and Sum
    responses and the checked code between them preserve the
    original engine and both links needed by opcodeHash160.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)


variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {base : Word} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b : State}

private theorem methodFrame
    (abi : Next.Resumes (fun x => writeSize ≤ (x - 0x7000).toNat) a b) :
    Framed a.mem b.mem 0x7000 writeSize := by
  intro x n away
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => away j (by omega)), abi.2.2.2 _ (away n (by omega))]

/-- The three protected words above the digest calls retain their values
through the actual service and linked instruction sequence. -/
theorem AfterSum.links (sum : AfterSum m sig signature key u s out)
    (start : ShaAt m i sig h signature key u)
    (write : WriteAt m sig signature key u back t w)
    (done : AfterWrite m sig signature key u w v)
    (ready : SumAt m sig signature key u v s) : HashLinks out.mem := by
  have returned := start.links.below write.1.1.1.effect (by decide)
  have called := returned.below write.1.2.1.effect (by decide)
  have prepared := called.below write.2.1.effect (by decide)
  have written := prepared.below (methodFrame done.abi) (by decide)
  have entered := written.below ready.1.effect (by decide)
  exact entered.below (methodFrame sum.abi) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
