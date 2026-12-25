import BtcLean.Impl.Btcd.RiscV.Machine
import BtcLean.Impl.ISA.SegwitImages
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.StackImages

/-!
  # The two ECDSA verifier constructors of btcd on RV64

  btcd has one constructor for legacy signatures and one for signatures of
  version-zero witness programs. The compiler emits the same instructions for
  both. Only the call targets and the tag of the result differ. One Boolean
  selects the constructor, so each block of code is proved once for both.

  Checked claims:
  * The two images have the same size.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

/-- The address of the constructor. It is newBaseSegwitSigVerifier for a
version-zero witness program and newBaseSigVerifier otherwise. -/
def makerBase : Bool → BitVec 64
  | false => btcdRV64NewBaseSigVerifierBase
  | true => btcdRV64NewBaseSegwitSigVerifierBase

/-- The code of the constructor. -/
def maker : Bool → Array (BitVec 8)
  | false => btcdRV64NewBaseSigVerifier
  | true => btcdRV64NewBaseSegwitSigVerifier

/-- The return link of the constructor in opcodeCheckSig. -/
def makerBack : Bool → BitVec 64
  | false => btcdRV64OpcodeCheckSigBase + 1728
  | true => btcdRV64OpcodeCheckSigBase + 1272

/-- The tag that selects the signature hash. -/
def makerTag : Bool → BitVec 64
  | false => 1
  | true => 2

/-- The fields of the engine at `vm` that select the constructor. A legacy
script has no witness program. Otherwise the program has version zero, and the
engine has a cache of signature hashes. -/
def Route : Bool → Word → Memory → Prop
  | false, vm, m => readLE m (vm + 392) 8 = 0
  | true, vm, m => readLE m (vm + 392) 8 ≠ 0 ∧ readLE m (vm + 384) 8 = 0 ∧
      readLE m (vm + 96) 8 ≠ 0

/-- A memory with the same fields selects the same constructor. -/
theorem Route.kept {w : Bool} {vm : Word} {m heap : Memory} (route : Route w vm m)
    (same : ∀ off, off = 96 ∨ off = 384 ∨ off = 392 →
      readLE heap (vm + BitVec.ofNat 64 off) 8 = readLE m (vm + BitVec.ofNat 64 off) 8) :
    Route w vm heap := by
  have one : readLE heap (vm + 392) 8 = readLE m (vm + 392) 8 := same 392 (.inr (.inr rfl))
  have two : readLE heap (vm + 384) 8 = readLE m (vm + 384) 8 := same 384 (.inr (.inl rfl))
  have three : readLE heap (vm + 96) 8 = readLE m (vm + 96) 8 := same 96 (.inl rfl)
  cases w
  · exact one.trans route
  exact ⟨one ▸ route.1, two.trans route.2.1, three ▸ route.2.2⟩

/-- Both constructors have 560 bytes. -/
theorem maker_size (w : Bool) : (maker w).size = 560 := by
  cases w <;> (set_option maxRecDepth 8192 in decide)

end BtcLean.Impl.ISA.RV64.Execute
