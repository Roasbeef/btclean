import SailVerifyKeyHashSingle
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubVerifyTrace

/-!
  # The accepted secp256k1 replies retain all client images

  Checked claims:
  * A writable parser result or private stack cannot modify
    the measured executable bytes under the original permissions.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {s t : State} {m heap : Memory}

/-- A one-byte read in executable memory is disjoint from
every writable range, including an empty private stack. -/
theorem codeGap {dst p : Word} {size : Nat}
    (write : Span permissions.writable dst size) (text : permissions.executable p) :
    DisjointRead dst size p 1 := by
  intro j hj
  have zero : j = 0 := by omega
  subst j
  rw [show p + BitVec.ofNat 64 0 = p by simp]
  by_contra! short
  have touched := write.2 _ short
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at touched
  exact permissions.protectedCode p text touched

/-- Preserving all one-byte code reads preserves the mappings
and their original alignment and access certificates. -/
theorem codeKept (images : Loaded permissions Images m)
    (reads : ∀ p, permissions.executable p → readLE heap p 1 = readLE m p 1) :
    Loaded permissions Images heap := by
  have same : Tokenizer.Keeps permissions.executable m heap := by
    intro p permission
    have eq := reads p permission
    rw [readByte, readByte] at eq
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq
  intro base code part
  obtain ⟨ex, bytes, cert⟩ := images base code part
  exact ⟨ex, same.mapped ex.2 bytes, cert⟩

/-- The exact private scratch and writable 64-byte result
admitted by a parser reply preserve all installed images. -/
theorem parserImages {code : Nat} {output : List UInt8}
    (images : Loaded permissions Images s.mem)
    (scratch : Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000))
    (dest : Span permissions.writable (s.regs 11) 64)
    (reply : ParserReply s t code output) : Loaded permissions Images t.mem :=
  codeKept images fun p text => reply.frame p 1 (codeGap scratch text) (codeGap dest text)

/-- Verification returns an integer and may change only its
writable scratch, leaving the same images in place. -/
theorem verifyImages {code : Nat} (images : Loaded permissions Images s.mem)
    (scratch : Span permissions.writable 0x7000 ((s.regs 2).toNat - 0x7000))
    (reply : VerifyABI s t code) : Loaded permissions Images t.mem :=
  codeKept images fun p text => reply.frame p 1 (codeGap scratch text)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.codeGap
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.codeKept
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.parserImages
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.verifyImages

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
