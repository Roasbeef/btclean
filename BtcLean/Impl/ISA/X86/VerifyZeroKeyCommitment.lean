import BtcLean.Impl.ISA.X86.VerifyZeroKeyLiteralBasis

/-!
  # Reaching the literal with the digest of the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * Advancing after OP_HASH160 keeps the locking program and empty alternative stack.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature : List UInt8} {address : Word}
  {call result ended : State} [supplied : Core.CallerMemory (BitVec 64)]

/-- The checked back edge after the digest advances to the literal
with a free reader and an unchanged three-item main stack. -/
theorem ZeroKeyPublished.advance (h : ZeroKeyPublished flags hash signature s call result ended)
    (source : Source hash ended.mem) (size : hash.length = 20) :
    ∃ loop, ZeroKeyAtCommitment hash signature
      (Core.SequencePool.headers 4) (Core.SequencePool.payload 2) ended loop := by
  have frame := h.literalFrame source
  obtain ⟨_, tls, _⟩ := h.control
  obtain ⟨_, script, _, fields, iter, _, _, _, _, _, empty⟩ := h.original
  have regs := h.regs
  rw [script] at regs
  obtain ⟨loop, run⟩ := frame.advance h.pc tls regs fields.2.2.1 iter h.rest.live
  refine ⟨loop, run, run.stack h.stack, h.rest.after ?_, ?_, h.supply.path run.path⟩
  · intro i hi
    have gap : DisjointRead (sp + 108#64) 4 (data + 2) 23 :=
      separate (by decide) (by decide) (by decide)
    have k : i < 23 := by simpa [size] using hi
    rw [run.mem]
    exact Scan.Framed.byte (m := ended.mem) (fun _ _ h => h.read_store _ _) gap k
  rw [run.mem]
  exact empty.after fun i hi =>
    ((DisjointRead.atOffsets sp (dst := 108#64) (src := 288#64)
      (width := 4) (count := 24) (by decide)).field i 8 hi).read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
