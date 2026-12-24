import BtcLean.Impl.ISA.X86.VerifyUnlockSecpCall

/-!
  # Returning from either x86-64 signature service

  Both services preserve the same nonvolatile registers. Their
  different memory contracts imply a common bound on writes.

  Checked claims:
  * The verifier resumes at the actual call link with its operands and saves.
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


/-- Restoring the ABI and preserving the verifier's saved words
returns both object pointers and the original checker digest pointer. -/
theorem SecpCall.resume {site off : Word} {image : Array (BitVec 8)}
    (h : SecpCall y a s site off image)
    (link : t.pc = readLE s.mem (s.regs 4) 8 ∧ t.regs 4 = s.regs 4 + 8)
    (kept : t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15)
    (thread : t.fsBase = s.fsBase ∧ t.directionFlag = false)
    (frame : Scan.Framed s.mem t.mem 0x27000 984) :
    AtParserTest y t off ∧ t.regs 3 = verifySP + 64 ∧ t.regs 5 = y.regs 12 ∧
      t.regs 12 = verifySP := by
  obtain ⟨bx, bp, key, high, next, last⟩ := kept
  obtain ⟨saved, addr, pub, r13, r14, r15⟩ := h.kept
  refine ⟨⟨link.1.trans h.link.2.2.1, ?_,
    ⟨high.trans r13, next.trans r14, last.trans r15⟩,
    ⟨thread.1.trans h.thread.1, thread.2⟩, h.saved.after frame, nestedFrame h.frame frame⟩,
    bx.trans saved, bp.trans addr, key.trans pub⟩
  rw [link.2, h.link.1]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
