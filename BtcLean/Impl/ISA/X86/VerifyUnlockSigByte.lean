import BtcLean.Impl.ISA.X86.VerifyUnlockSigResume
import BtcLean.Impl.ISA.Spend.SignaturePush

/-!
  # The empty CScript now contains exactly the first signature byte

  The builder inserts the direct length, OP_PUSHDATA1 or OP_PUSHDATA2.
  The independent push header uses the whole signature, including
  its final hash-type byte.

  Checked claims:
  * The direct count becomes one and byte zero holds the original marker.
  * This byte starts the independently parsed signature encoding.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Signature
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original argument byte is outside all helper spills and both
stores install its value with a direct count of one. -/
theorem SignatureInsert.installed
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (ret : InsertReturn signature.length z out) :
    readLE out.mem (helperSP + 80 + 28) 4 = 1 ∧ out.mem (helperSP + 80) = z.mem (z.regs 2) := by
  obtain ⟨stub, _, _, st, _⟩ := ret.via
  have saved : readLE stub.mem (z.regs 2) 1 = readLE z.mem (z.regs 2) 1 := by
    apply AtShift.frame st
    rw [h.called.args.2.2, markerOffset]
    split_ifs <;> exact separate (by decide) (by decide) (by decide)
  rw [ret.mem, inserted, ← st.mem, placed, saved]
  constructor
  · rw [DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      ← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  simp [storeLE, word, Btcd.RiscV.readByte, BitVec.truncate]

/-- The one-byte direct object is the first byte of the exact push
header. The remaining header and the unchanged signature parse to
one token with no trailing bytes. -/
theorem SignatureInsert.one
    (h : SignatureInsert hash signature key array ptr address v u entry s t z)
    (ret : InsertReturn signature.length z out) (bound : signature.length ≤ 520) :
    Core.Storage out.mem (helperSP + 80) (helperSP + 80) 1 ∧
      ∃ op extra, Core.ScriptRange out.mem (helperSP + 80) (helperSP + 81) [op] ∧
        Spend.signatureHeader signature = op :: extra ∧
        Script.pushEncoding signature = op :: (extra ++ signature) ∧
        Script.Token.read op (extra ++ signature) = some (⟨op, signature⟩, []) := by
  obtain ⟨count, first⟩ := h.installed ret
  obtain ⟨op, extra, header, parse⟩ := Spend.signatureHeader_read bound
  have encode : Script.pushEncoding signature = op :: (extra ++ signature) := by
    rw [Spend.signaturePush bound, header, List.cons_append]
  have head := h.head
  rw [encode, List.head?_cons, Option.some.injEq] at head
  refine ⟨.inl ⟨count, by decide, rfl⟩, op, extra, ⟨rfl, by simp, ?_⟩, header, encode, parse⟩
  intro i hi
  have zero : i = 0 := by simp at hi; omega
  subst i
  rw [show word 0 = 0 from rfl, VectorFrame.addZero, first, head]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
