import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteReturned

/-!
  # RV64 checker table and signature release target

  The loader uses the actual relative relocation addends at the two
  function slots. The checker pointer survives all previous writes. The
  release stub loads a separate resolved C library address.

  Checked claims:
  * ScriptImage.checker binds the object, ECDSA and verification entries.
  * releaseReply uses the free service only at its exact call site.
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
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open VerifySequencePool (respond)
open VerifySequenceFixture (ordered)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker object still points to the relocated address point.
Its first entry is the pinned ECDSA method and its offset-48 entry
agrees with the second virtual comparison in that method. -/
theorem ScriptImage.checker (h : ScriptImage script m) (size : script.length ≤ 10000) :
    readLE m 0x4800 8 = coreRV64TransactionCheckerVTableBase + 16 ∧
    readLE m (coreRV64TransactionCheckerVTableBase + 16) 8 =
      coreRV64CheckECDSASignatureBase ∧
    readLE m (coreRV64TransactionCheckerVTableBase + 16 + 48) 8 = 0x64ed34 := by
  have loc : Span staticByte 0x4800 8 := by
    apply EngineWitness.interval (by decide)
    intro x lo hi
    unfold staticByte
    rw [show (0x4800 : Word).toNat = 0x4800 from rfl] at lo hi
    omega
  rw [Tokenizer.Keeps.read h loc]
  exact ⟨EngineWitness.Segment.readFieldWith (i := imageIndex 0x4800) (ordered size) rfl,
    h.field size rfl (by decide), h.field size rfl (by decide)⟩

omit supplied in
/-- The resolved release takes the temporary allocation at the
actual continuation and leaves modeled client memory intact. -/
theorem releaseReply (pc : s.pc = 0x5600)
    (link : s.regs 1 = coreRV64EvalCheckSigBase + 604) (arg : s.regs 10 = signatureBuffer) :
    respond s = some ⟨s.regs 1, s.regs, s.mem⟩ := by
  rw [respond, pc, link, arg]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
