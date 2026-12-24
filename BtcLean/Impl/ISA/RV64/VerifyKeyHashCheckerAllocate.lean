import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerSignatureCall
import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthSpace

/-!
  # The RV64 signature allocation after signature deletion

  The builder has already released its temporary storage. The signing
  checker reuses that address for a separate allocation with the exact
  signature size and an unchanged live caller.

  Checked claims:
  * The service returns at the actual checker link.
  * The returned region is disjoint from every retained object.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

/-- The allocation reached from the signature vector has the supplied
size and resumes immediately after the linked call. -/
theorem checkerNewReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64CheckECDSASignatureBase + 224)
    (arg : s.regs 10 = word n) (pos : 0 < n) (bound : n ≤ 520) :
    respond s = some (allocate s signatureBuffer) := by
  have count : (s.regs 10).toNat = n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link, count,
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by
      rintro (h | h | h) <;> have := h.1 <;> contradiction),
    ite_eq_left ⟨rfl, pos, bound⟩]

/-- An allocation uses the linked checker request and returns a
fresh signature region without disturbing any retained byte. -/
def SignatureAllocation (keep : Word → Prop) (n : Nat) (s t : State) : Prop :=
  s.pc = coreRV64OperatorNewBase ∧ s.regs 1 = coreRV64CheckECDSASignatureBase + 224 ∧
    s.regs 2 = deleteFrame ∧ deleteFrame.toNat % 16 = 0 ∧ s.regs 10 = word n ∧
    0 < n ∧ n ≤ 520 ∧ respond s = some t ∧ GetOp.Resumes keep s t ∧
    t.regs 10 = signatureBuffer ∧ t.mem = s.mem ∧
    Core.Heap.Fresh keep permissions.readable permissions.writable 0 0 signatureBuffer n

/-- All original caller objects lie below the region returned by
the linked request for the actual signature. -/
theorem BeforeBuffer.allocateSignature [room : StackRoom (BitVec 64)]
    (h : BeforeBuffer ptr address array signature key)
    (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64CheckECDSASignatureBase + 224) (top : s.regs 2 = deleteFrame)
    (arg : s.regs 10 = word signature.length)
    (pos : 0 < signature.length) (bound : signature.length ≤ 520) :
    SignatureAllocation (retained ptr address array signature key) signature.length s
      (VerifyWitness.allocate s signatureBuffer) := by
  refine ⟨pc, link, top, by decide, arg, pos, bound, checkerNewReply pc link arg pos bound,
    VerifyPairExample.allocated _ _ _, rfl, rfl, ?_⟩
  have addr : signatureBuffer.toNat = 0x4600000 := rfl
  exact Core.SequencePool.space VerifySequencePool.access (by decide) (by omega)
    (by decide) fun x lo _ hx => (h x hx).not_ge lo

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
