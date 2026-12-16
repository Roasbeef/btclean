import BtcLean.Impl.ISA.RV64.VerifyKeyHashLaxLayout
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerEmpty

/-!
  # Linking the lax header to the verifier input

  Checked claims:
  * Every initialization response retains the bounded body and its actual source.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open Tokenizer (word)
open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 2048

variable {r q : Nat → Word} {m : Memory} {s t : State}
  {n i k : Nat} {xs ys : List UInt8} {tag : UInt8}

variable [supplied : Core.CallerMemory (BitVec 64)]
  {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c v w : State}

/-- The admitted compact initializer preserves the exact signature bytes
at the original pointer, with the final method byte already removed. -/
theorem entry (init : AtCompact a b)
    (start : CheckerResumed hash signature key ptr address array r q digest s)
    (h : AtPubParse key s v t) (der : AtDer encode signature key v t w a)
    (size : hash.length = 20) (limit : signature.length ≤ 520) (reply : CompactReply b c) :
    Linked c.mem ∧ c.pc = coreRV64ParseDerLaxBase + 82 ∧ PairHeld a.regs c.regs ∧
      c.regs 8 = word signature.dropLast.length ∧
      Input c.mem signature.dropLast.length 0 signature.dropLast := by
  obtain ⟨pc, kept, _, frame, _⟩ := init.resumed reply
  obtain ⟨_, _, _, src, count, _⟩ := der.entry
  have writes := h.writesBelow (der.scratch.trans frame.scratch)
  have short := start.shorter
  rw [start.locals.2.1] at short
  have data := writes.shorter limit short
  have bound : signature.dropLast.length < 520 := by rw [List.length_dropLast]; omega
  refine ⟨((writes.image start.memory.inputs.image).pubKey size).2.2, pc,
    ⟨kept.1, kept.2.2.1.trans src, kept.2.2.2⟩, kept.2.1.trans count,
    bound, Nat.zero_add _, ?_⟩
  rw [show signatureBuffer + word 0 = signatureBuffer from BitVec.add_zero _]
  refine ⟨?_, by omega, data.2⟩
  simp [word, signatureBuffer]
  omega

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Lax
