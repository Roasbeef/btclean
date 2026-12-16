import BtcLean.Impl.ISA.RV64.EngineWitnessProofOrigin
import BtcLean.Impl.ISA.RV64.EngineWitnessProofImages

/-!
  # Preservation across the exceptional signing call

  Checked claims:
  * The signing return retains every read above the argument area.
  * The checker record and both saved words stay within the caller stack.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- All reads above the signing argument area survive. -/
def ProofUpper (m heap : Memory) : Prop :=
  ∀ a n, (removalSP + 56).toNat ≤ a.toNat → a.toNat + n ≤ patternPtr.toNat →
    readLE heap a n = readLE m a n

/-- The digest and removal continuations preserve the same upper stack. -/
theorem VerifierDigest.top {msgBytes : List UInt8} (ret : VerifierDigest u c msgBytes)
    (entry : LegacyHashAt m body i h code method j t u) : ProofUpper j.mem c.mem := by
  intro a n lo hi
  have start : removalSP.toNat ≤ a.toNat := le_trans (by decide) lo
  have stop : a.toNat + n ≤ singlePtr.toNat := le_trans hi (by decide)
  rw [ret.upper a n start stop, entry.upper a n start hi]
  · exact separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  exact separate (by decide) (by omega) (.inl (le_trans (by decide) lo))

/-- On missing-output SINGLE, the digest and removal continuations preserve the same upper stack. -/
theorem SingleReturned.top (ret : SingleReturned u b c)
    (entry : LegacyHashAt m body i h code method j t u) : ProofUpper j.mem c.mem :=
  ret.verifier.top entry

/-- The checker record is the only write before the first helper call. -/
theorem ProofDispatch.frame (dispatch : ProofDispatch c e) : Framed c.mem e.mem proofRecord 104 :=
  dispatch.mem.symm ▸ proofPrepared_frame

/-- The direct dispatch and both helper prologues stay inside 264 bytes. -/
theorem ProofInvoke.frame (invoke : ProofInvoke c f g) (dispatch : ProofDispatch c e)
    (route : ProofRoute e f) : Framed c.mem g.mem cryptoSP 264 := by
  intro a n gap
  have first := gap.storeField 0 8 (by decide)
  rw [BitVec.add_zero] at first
  rw [invoke.mem, route.mem, first.read_store, DisjointRead.read_store,
    dispatch.frame _ _ (gap.storeField 160 104 (by decide))]
  exact gap.storeField 80 8 (by decide)

/-- The 104-byte record preserves the selected user's external data. -/
theorem ProofDispatch.kept (dispatch : ProofDispatch c e) :
    Core.Heap.Preserved live old 296 c.mem e.mem :=
  fun _ _ held safe => dispatch.frame _ _ (outside (by decide) (by decide) held safe)

/-- Saving the first return word preserves the caller's external data. -/
theorem ProofRoute.kept (route : ProofRoute e f) :
    Core.Heap.Preserved live old 296 e.mem f.mem := by
  intro a n held safe
  rw [route.mem]
  exact (outside (by decide) (by decide) held safe).read_store _ _

/-- The checker record and both link saves preserve all protected objects. -/
theorem ProofInvoke.kept (invoke : ProofInvoke c f g) (dispatch : ProofDispatch c e)
    (route : ProofRoute e f) : Core.Heap.Preserved live old 296 c.mem g.mem :=
  fun _ _ held safe => invoke.frame dispatch route _ _ (outside (by decide) (by decide) held safe)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
