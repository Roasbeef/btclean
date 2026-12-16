import BtcLean.Impl.ISA.X86.EngineWitnessSigOrigin
import BtcLean.Impl.ISA.X86.EngineWitnessDispatchBase

/-!
  # The handler and engine survive ECDSA and deletion

  Checked claims:
  * The upper frame and the separate low-memory guarantee cover the caller reads.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)
open BtcLean.Impl.Btcd.RiscV (readByte)

variable {q r : State}

/-- Each read outside the private stack and below the item array survives.
A byte below the stack uses the external frame. Every other byte uses
the active caller interval, including the engine and its script array. -/
theorem CheckUpper.locals (upper : CheckUpper m heap)
    (kept : Core.Heap.Preserved live old 296 m heap) : SigLocals m heap := by
  have same : Keeps (fun a => prior 2 a ∧
      (child old).toNat - 0x7000 ≤ (a - 0x7000).toNat) m heap := by
    rintro a ⟨bound, away⟩
    suffices readLE heap a 1 = readLE m a 1 by
      rw [readByte, readByte] at this
      simpa [BitVec.truncate, BitVec.zeroExtend] using congrArg (BitVec.truncate 8) this
    change a.toNat < (window 2).toNat at bound
    have high : (window 2).toNat ≤ patternPtr.toNat := by decide
    have fit : patternPtr.toNat ≤ 2 ^ 64 := by decide
    by_cases low : a.toNat < 0x7000
    · refine kept _ _ (interval (by omega) ?_) (separate (by decide) (by omega)
        (.inr (by change _ ≤ 0x7f38; omega)))
      intro x _ last
      exact ⟨by omega, .inl (by omega)⟩
    have first : (removalSP + 160).toNat ≤ (child old).toNat := by decide
    have upperChild : 0x7000 ≤ (child old).toNat := by decide
    rw [BitVec.toNat_sub_of_le (by exact Nat.le_of_not_lt low)] at away
    change _ ≤ a.toNat - 0x7000 at away
    exact upper _ _ (by omega) (by omega)
  exact fun _ _ held gap => same.read ⟨held.1, fun i hi => ⟨held.2 i hi, gap i hi⟩⟩

/-- The complete cache test, selector, primitive and four return
sequences leave the earlier higher caller fields unchanged. -/
theorem CryptoReturned.locals (back : CryptoReturned r s t) (grant : CryptoGrant scratch f s)
    (call : CryptoAt d e f) (route : SelectorAt d e) (reached : DispatchAt j y d)
    (kept : Core.Heap.Preserved live old 296 j.mem d.mem) : SigLocals j.mem t.mem := by
  rw [back.mem]
  exact (reached.upper.locals kept).trans (.frame (grant.frameAll call route)
    (by decide) (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
