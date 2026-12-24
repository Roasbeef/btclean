import BtcLean.Impl.ISA.X86.VerifyUnlockSecpVerdict
import BtcLean.Impl.ISA.X86.EvalPubKeyVerified

/-!
  # The x86-64 ECDSA verifier returns to its own checker

  The verifier tests the low 32 bits from the ECDSA call and writes
  a Boolean to AL. Upper bits of the register remain unspecified by
  the result. The checker's stack and caller registers are restored.

  Checked claims:
  * Every permitted verification response yields the original checker return.
  * The Boolean in AL is the test of the earlier returned digest and local operands.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

variable {epilogue : Option State}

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


variable {tx : Tx} {i : Nat} {coin : Coin} {ptr address array : Word}
  {method : UInt8} {v first entry choice : State}

/-- The caller resumes at the original checker with the one-byte
result of the public key verifier and its nonvolatile registers restored. -/
structure VerifierResult (y z : State) (ok : Bool) : Prop where
  /-- Only the low byte is the C++ Boolean. -/
  result : (z.regs 0).truncate 8 = if ok then 1 else 0
  /-- The checker resumes with a balanced stack after its direct call. -/
  site : z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP
  /-- Every callee-saved register is restored to the original checker value. -/
  kept : z.regs 3 = y.regs 3 ∧ z.regs 5 = y.regs 5 ∧ z.regs 12 = y.regs 12 ∧
    z.regs 13 = y.regs 13 ∧ z.regs 14 = y.regs 14 ∧ z.regs 15 = y.regs 15
  /-- The saved thread base is restored and the direction flag is clear. -/
  thread : z.fsBase = 0x6000 ∧ z.directionFlag = false
  /-- Any service writes remain strictly below the caller's live frame. -/
  frame : Scan.Framed y.mem z.mem 0x27000 1024

/-- The linked verifier epilogue converts the service integer into
the expected Boolean byte and restores the original checker frame. -/
theorem AtParserTest.verified [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtParserTest y b 208) (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (result : (b.regs 0).truncate 32 = if returnedTest y then 1 else 0) :
    Returns permissions b (VerifierResult y · (returnedTest y)) := by
  obtain ⟨code, ex⟩ := ((source.afterVerifier h.frame).parsers size).verify
  obtain ⟨guard, bx, bp, saved, link⟩ := h.saved
  have ret := Eval.PubKey.verified (f := b.flags) (r := b.regs) (fs := b.fsBase)
    code ex h.stack (readable (by decide))
    (by rw [h.thread.1]; exact readable (by decide))
    (by rw [h.thread.1]; exact guard) (by rw [link]; decide)
  rw [← h.pc] at ret
  obtain ⟨before, z, trace, decode, step, site, mem, fs, top, status, r3, r5, r12,
      r13, r14, r15, _⟩ := ret
  have ran : CheckedTrace permissions b before := trace
  refine ⟨before, z, ran, decode, step, ?_, ⟨site.trans link, top⟩,
    ⟨r3.trans bx, r5.trans bp, r12.trans saved, r13.trans h.kept.1,
      r14.trans h.kept.2.1, r15.trans h.kept.2.2⟩,
    ⟨fs.trans h.thread.1, (CheckedTrace.direction (ran.tail step)).trans h.thread.2⟩, ?_⟩
  · rw [status, result]
    cases returnedTest y <;> decide
  rw [mem]
  exact h.frame

/-- Every allowed verification response reaches the checker with the
test of the original operands in AL, including all permitted scratch. -/
theorem VerifyRequest.finish (call : VerifyRequest y t s) (rep : Faithful encode sig)
    (route : LegacyHashReturn tx i coin hash signature key ptr address array method
      v first entry choice y epilogue)
    (size : hash.length = 20) (shape : Spend.HasKeyShape key)
    (pair : Pair32 signature.dropLast left right)
    (pub : KeyResult encode key 1 (ShaReply.argument b.mem verifySP 64))
    (h : ParsedDer sig left right y b e u out) (after : Normalized sig y b out t)
    (reply : VerifyReply encode sig s z) :
    Returns permissions z (VerifierResult y · (returnedTest y)) := by
  let _ := Core.Legacy.caller tx i coin
  exact (call.resume reply).verified route.memory.source size
    (call.verdict rep route shape pair pub h after reply)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
