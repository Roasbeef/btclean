import BtcLean.Impl.ISA.X86.VerifyUnlockSecpNormalize
import BtcLean.Impl.ISA.Core.SecpReadback

/-!
  # The x86-64 in-place normalization reply

  The input is the actual RDX object. The ABI may change scratch,
  the object at RSI and volatile registers. Its status reports whether
  the scalar changed and does not decide signature validity.

  Checked claims:
  * The request admits an ABI reply from the compact scalars.
  * Every admitted reply leaves the parsed key intact and resumes at +187.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


/-- The in-place reply relates the read input bytes and the written
signature to an arbitrary witness of the common normalization contract. -/
def NormalizeReply (sig : Nat → Nat → Vector UInt8 64) (s t : State) : Prop :=
  ∃ r z code output, NormalizeResult sig r z (ShaReply.argument s.mem (s.regs 2) 64) code output ∧
    ParserReply s t code output

/-- The normalized object and the original parsed key coexist in the verifier.
The status describes the change of scalar, independent of the next call. -/
structure Normalized (sig : Nat → Nat → Vector UInt8 64) (y b a t : State) : Prop where
  /-- The exact saved link and original checker frame survive normalization. -/
  test : AtParserTest y t 187
  /-- The verifier can recover all three operands from its nonvolatile registers. -/
  args : t.regs 3 = verifySP + 64 ∧ t.regs 5 = y.regs 12 ∧ t.regs 12 = verifySP
  /-- The public key object remains the actual SEC1 response. -/
  publicKey : ShaReply.argument t.mem verifySP 64 = ShaReply.argument b.mem verifySP 64
  /-- The actual before and after bytes and status obey the scalar contract. -/
  signature : ∃ r z code, NormalizeResult sig r z (ShaReply.argument a.mem (verifySP + 64) 64)
    code (ShaReply.argument t.mem (verifySP + 64) 64) ∧
    (t.regs 0).truncate 32 = BitVec.ofNat 32 code

/-- The successful compact parse supplies a concrete in-place reply. -/
theorem NormalizeRequest.reply (call : NormalizeRequest y out s)
    (h : ParsedDer sig left right y b e u out) (pair : Pair32 signature left right) :
    ∃ t, NormalizeReply sig s t := by
  obtain ⟨lo, hi⟩ := pair.inRange h.compact
  have compact := ((pair.compact lo hi).mp h.compact).2
  obtain ⟨t, post⟩ := ParserReply.realize s call.1.thread.2 (normalizeCode (natOfBytes right))
    (sig (natOfBytes left) (Secp256k1.Ecdsa.normalizeS (natOfBytes right))).toList (by simp)
  refine ⟨t, natOfBytes left, natOfBytes right, _, _, ?_, post⟩
  rw [call.input, compact]
  exact normalizeResult sig lo hi

/-- Every in-place reply restores the verifier, preserves the key and
writes the entire normalized object to the original signature slot. -/
theorem NormalizeRequest.resume (call : NormalizeRequest y out s)
    (h : ParsedDer sig left right y b e u out) (reply : NormalizeReply sig s t) :
    Normalized sig y b out t := by
  obtain ⟨r, z, code, output, result, abi⟩ := reply
  have frame : Scan.Framed s.mem t.mem 0x27000 984 := by
    intro a n gap
    apply abi.frame
    · rw [call.1.link.1]
      exact fun j hj => (by decide : (verifySP - 8).toNat - 0x27000 ≤ 984).trans (gap j hj)
    rw [call.1.object.1]
    exact gap.storeField 912 64 (by decide)
  obtain ⟨test, args⟩ := call.1.resume abi.link abi.kept abi.thread frame
  have key := abi.keepsKey (by rw [call.1.link.1]; decide) call.1.object.1
  refine ⟨test, args, key.trans (call.1.objects.1.trans h.publicKey),
    r, z, code, ?_, abi.result⟩
  rw [← call.input, ← call.1.object.1, abi.installedBytes]
  exact result

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
