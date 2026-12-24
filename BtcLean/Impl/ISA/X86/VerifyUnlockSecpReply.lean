import BtcLean.Impl.ISA.X86.VerifyUnlockSecpVerify

/-!
  # An ECDSA reply at the x86-64 verifier's final call

  The service reads all three operands from their argument registers.
  It returns an integer in EAX and can change volatile registers and
  scratch strictly below its saved link.

  Checked claims:
  * A reached key and normalized object admit a concrete response.
  * Every response resumes the verifier at the actual saved link.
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


/-- The verification primitive writes no caller-owned object. Its
scratch ends below the pushed link and its C return value occupies EAX. -/
structure VerifyABI (s z : State) (code : Nat) : Prop where
  /-- The return restores the stack pointer from the saved link. -/
  link : z.pc = readLE s.mem (s.regs 4) 8 ∧ z.regs 4 = s.regs 4 + 8
  /-- The low 32 register bits are the specified integer. -/
  result : (z.regs 0).truncate 32 = BitVec.ofNat 32 code
  /-- The service preserves all six nonvolatile registers. -/
  kept : z.regs 3 = s.regs 3 ∧ z.regs 5 = s.regs 5 ∧ z.regs 12 = s.regs 12 ∧
    z.regs 13 = s.regs 13 ∧ z.regs 14 = s.regs 14 ∧ z.regs 15 = s.regs 15
  /-- The thread base remains unchanged and the direction flag is clear. -/
  thread : z.fsBase = s.fsBase ∧ z.directionFlag = false
  /-- The allowed scratch ends before the saved return address. -/
  frame : Scan.Framed s.mem z.mem 0x27000 ((s.regs 4).toNat - 0x27000)

/-- The actual key, signature and digest operands determine the
verification integer under the shared mathematical contract. -/
def VerifyReply (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (s z : State) : Prop :=
  ∃ point r v code, VerifyResult encode sig point r v (ShaReply.argument s.mem (s.regs 1) 64)
    (ShaReply.argument s.mem (s.regs 6) 64) (ShaReply.argument s.mem (s.regs 2) 32) code ∧
    VerifyABI s z code

/-- The reached request admits a response using the original point
and the actual normalized pair, with all caller memory unchanged. -/
theorem VerifyRequest.reply (call : VerifyRequest y t s) (h : Normalized sig y b out t)
    (pub : KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64)) :
    ∃ z, VerifyReply encode sig s z := by
  obtain ⟨point, pk⟩ : ∃ p, Secp256k1.parseSec1 key = some p := by
    cases e : Secp256k1.parseSec1 key with
    | none => exact (Nat.one_ne_zero (pub.zero_iff.mpr e)).elim
    | some p => exact ⟨p, rfl⟩
  obtain ⟨x, v, status, norm, _⟩ := h.signature
  obtain ⟨keyObj, normal, digest⟩ := call.inputs h
  let msg := ShaReply.argument s.mem (s.regs 2) 32
  have width : msg.length = 32 := by simp [msg, ShaReply.argument]
  let code := verifyCode point x (Secp256k1.Ecdsa.normalizeS v) msg
  let r := put (put s.regs 4 (s.regs 4 + 8)) 0 (word code)
  let z : State := ⟨readLE s.mem (s.regs 4) 8, r, s.flags, s.mem, s.fsBase⟩
  refine ⟨z, point, x, Secp256k1.Ecdsa.normalizeS v, code, ?_, ⟨rfl, rfl⟩, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, call.1.thread.2⟩, fun _ _ _ => rfl⟩
  · rw [keyObj, normal, ((Core.SecpParse.parsed pk).mp pub).2, norm.low.1]
    exact verifyResult encode sig pk norm.1 norm.low.2 width
  change (word code).truncate 32 = _
  simp [word, BitVec.truncate]

/-- Verification replies preserve the caller and resume at offset 208. -/
theorem VerifyRequest.resume (call : VerifyRequest y t s) (reply : VerifyReply encode sig s z) :
    AtParserTest y z 208 := by
  obtain ⟨_, _, _, _, _, abi⟩ := reply
  refine (call.1.resume abi.link abi.kept abi.thread ?_).1
  intro a n gap
  apply abi.frame
  rw [call.1.link.1]
  exact fun j hj => (by decide : (verifySP - 8).toNat - 0x27000 ≤ 984).trans (gap j hj)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
