import BtcLean.Impl.ISA.X86.EvalLegacyScanStart
import BtcLean.Impl.ISA.X86.EvalLegacyScanRestart
import BtcLean.Impl.ISA.X86.VerifyUnlockScanWalk

/-!
  # The caller slots for both script passes

  Each setup initializes the local iterator. Only the first pass
  writes the original pointer and saves the writer.

  Checked claims:
  * Each setup preserves the active record offset and input fields.
  * The first setup also supplies both original pointers to the reader.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

/-- The first pass writes the saved begin pointer, receiver and iterator.
The second pass only resets that iterator. -/
def scanLocal (m : Memory) (counting : Bool) : Memory :=
  if counting then scanSetup m hashSP scriptCode writerContext
    else storeLE 8 m (hashSP + 168) scriptCode

/-- The setup effect stays inside these three local fields. -/
theorem scanLocal_effect (m : Memory) (counting : Bool) (a : Word) (k : Nat)
    (low : DisjointRead (hashSP + 8) 8 a k)
    (save : DisjointRead (hashSP + 56) 8 a k)
    (high : DisjointRead (hashSP + 168) 8 a k) :
    readLE (scanLocal m counting) a k = readLE m a k := by
  cases counting
  · exact high.read_store ..
  exact (high.read_store ..).trans ((save.read_store ..).trans (low.read_store ..))

/-- The setup preserves the protected loop fields and every byte of
the receiver, and initializes the iterator to the original pointer. -/
theorem scanLocal_frame (m : Memory) (counting : Bool) :
    let heap := scanLocal m counting
    InputFrame m heap ∧ Scan.Framed m heap (hashSP - 96) 272 ∧
      readLE heap (hashSP + 16) 8 = readLE m (hashSP + 16) 8 ∧
      readLE heap (hashSP + 168) 8 = lockAt 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a k lo slot hi
    exact scanLocal_effect m counting a k (lo.storeField 4176 8 (by decide))
      slot (hi.storeField 96 8 (by decide))
  · intro a k gap
    exact scanLocal_effect m counting a k (gap.storeField 104 8 (by decide))
      (gap.storeField 152 8 (by decide)) (gap.storeField 264 8 (by decide))
  · apply scanLocal_effect
    all_goals exact separate (by decide) (by decide) (by decide)
  cases counting <;> simp only [scanLocal, scanSetup, Bool.false_eq_true, ↓reduceIte,
    Scan.read_eight] <;> decide

/-- In either pass the saved pointer still names the original bytes.
The counting pass also saves the writer for restoration. -/
theorem scanLocal_saved (m : Memory) (counting : Bool)
    (prior : counting = false → readLE m (hashSP + 8) 8 = scriptCode) :
    let heap := scanLocal m counting
    readLE heap (hashSP + 8) 8 = scriptCode ∧
    (counting = true → readLE heap (hashSP + 56) 8 = writerContext) := by
  cases counting
  · exact ⟨(DisjointRead.read_store (separate (by decide) (by decide) (by decide)) _ _).trans
      (prior rfl), by intro h; contradiction⟩
  simp (disch := decide) only [scanLocal, scanSetup, ↓reduceIte, DisjointRead.read_field,
    Scan.read_eight, true_implies, and_self]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
