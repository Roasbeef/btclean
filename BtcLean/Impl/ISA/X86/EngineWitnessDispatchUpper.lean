import BtcLean.Impl.ISA.X86.ExecuteDispatchFill
import BtcLean.Impl.ISA.X86.EngineWitnessSingleReturn

/-!
  # Above the exceptional signing digest

  Checked claims:
  * The original caller, program and operand slots survive
    the digest allocation and one-byte store.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment high)

/-- The words from the saved BP through both upper callers survive.
The script storage and active engine are in the same interval. -/
def CheckUpper (m heap : Memory) : Prop :=
  ∀ (a : Word) (n : Nat), (removalSP + 160).toNat ≤ a.toNat → a.toNat + n ≤ patternPtr.toNat →
    readLE heap a n = readLE m a n

/-- The signing prologue, grant and result store all leave the
upper verifier frame and its original operands intact. -/
theorem SingleReturned.upper (returned : SingleReturned g y) (grant : SingleGrant scratch k g)
    (req : SingleRequest v k) (cut : SigningCut u v 75)
    (entry : LegacyHashAt m body i hash bytes method j t u) :
    CheckUpper j.mem y.mem := by
  intro addr n lo hi
  have bound := hi.trans (by decide : patternPtr.toNat ≤ 2 ^ 64)
  have high := hi.trans (by decide : patternPtr.toNat ≤ singlePtr.toNat)
  have held := grant.keeps.read (bufferCaller (by decide)
    (le_trans (by decide) lo) high)
  rw [returned.mem, DisjointRead.read_store (separate (by decide) bound (.inr high)),
    held, req.mem, DisjointRead.read_store (separate (by decide) bound (.inl
      (le_trans (by decide) lo))), cut.mem,
    signingSaved_frame _ _ (separate (by decide) bound (.inl (le_trans (by decide) lo)))]
  exact entry.upper _ _ (le_trans (by decide) lo) hi

/-- The allocated result is outside the source image and
the single-byte update preserves the rest of the protected memory. -/
theorem SingleReturned.kept (returned : SingleReturned g y) (grant : SingleGrant scratch k g)
    (req : SingleRequest v k) (cut : SigningCut u v 75)
    (entry : LegacyHashAt m body i hash bytes method j t u) :
    Core.Heap.Preserved live old 296 m y.mem := by
  apply (entry.kept.trans (grant.kept req cut)).trans
  apply bufferExternal (sp := signingSP) (ptr := singlePtr) (by decide) (by decide) (by decide)
  intro addr hold
  have no : ¬(addr - singlePtr).toNat < 1 := by
    have lt := hold.1
    rw [BitVec.toNat_sub]
    omega
  rw [returned.mem, storeLE, ite_eq_right no]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
