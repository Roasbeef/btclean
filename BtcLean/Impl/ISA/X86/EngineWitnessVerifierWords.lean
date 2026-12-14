import BtcLean.Impl.ISA.X86.EngineWitnessVerifierLayout

/-!
  # The x86-64 engine’s original MsgTx copy

  Checked claims:
  * Each of the eight words in the engine agrees with the selected transaction.
  * The original input index and both script headers remain in their fixed fields.
  * The current locking index comes from the final charged dispatch.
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

open RV64.NewEngine (txCopy)

/-- The engine retains every fixed field in its prefix through the two script headers. -/
theorem FromConstructor.prefix (held : FromConstructor m i sig h heap)
    (off : Word) (n : Nat) (fits : off.toNat + n ≤ 152) :
    let r := Split.regs i (Script.payToPubKeyHashScript h)
    let model := completed m (window 0) (window 1) 0xc000 (word sig.length) (word sig.length)
      r (window 2) (window 3)
    readLE heap (window 0 + off) n = readLE model (window 0 + off) n := by
  apply held.engine off n (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simpa [word] using
      (show DisjointRead _ _ (window 0) 152 from
        separate (by decide) (by decide) (by decide)).field off.toNat n fits

/-- The constructor's eight stores copy precisely the caller's 64-byte
transaction header, including the output slice and the lock time. -/
theorem completedWord (m : Memory) (vm pair script len cap : Word) (r : Nat → Word)
    (main alt : Word) (j : Nat) (hj : j < 8) :
    readLE (completed m vm pair script len cap r main alt) (vm + (8 + word (8 * j))) 8 =
      readLE m (r 7 + word (8 * j)) 8 := by
  interval_cases j <;>
    simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
      word, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field,
      Scan.read_eight]

/-- The original input index and each transaction word are those of the
selected caller, even after both handler pops and the legacy branch. -/
theorem FromConstructor.transaction (held : FromConstructor m i sig h heap) :
    readLE heap (window 0 + 72) 8 = word i ∧
      ∀ j, j < 8 → readLE heap (window 0 + 8 + word (8 * j)) 8 =
        readLE m (0x2000 + word (8 * j)) 8 := by
  let r := Split.regs i (Script.payToPubKeyHashScript h)
  constructor
  · rw [held.prefix 72 8 (by decide)]
    exact (completed_input m (window 0) (window 1) 0xc000 (word sig.length) (word sig.length)
      r (window 2) (window 3)).1
  intro j hj
  rw [BitVec.add_assoc, held.prefix _ _ (by interval_cases j <;> decide)]
  exact completedWord m _ _ _ _ _ r _ _ j hj

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
