import BtcLean.Impl.ISA.X86.VerifyNullEncodingKey

/-!
  # The two Core encoding returns on the OP_0 branch

  Checked claims:
  * The original operands, saved registers and checker pointer survive both calls.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (headers)
open Eval.Checker
open Eval.Consensus (argument)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8}
  {origin start t done last target before checked entry out final first
    s u v w z sigEntry signed keyEntry middle result back prev ip : State}
  {m heap : Memory} {array : Word}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The two encoding calls leave the original operands ready for
dispatch to Core's transaction checker. -/
structure NullEncoded (flags : Script.Flags) (hash key : List UInt8) (array : Word)
    (last out result : State) : Prop where
  /-- Both real returns follow the count tests on the same execution. -/
  path : ∃ first signed, NullEncodingReady flags hash key array last out first ∧
    NullSignaturePassed flags array first signed ∧ KeyEncoded flags array signed result
  /-- The encoding calls write only below the enclosing helper's locals. -/
  reads : Scan.Framed out.mem result.mem findSP 192
  /-- The callee-saved registers still name the same inputs. -/
  saved : ∀ j, j ∈ [3, 5, 12, 13, 14, 15] → result.regs j = last.regs j
  /-- The caller still owns both input slots. -/
  stack : ItemStack permissions live result.mem sp array 4 [(0, []), (keySlot, key)]
  /-- The corresponding loaded code and table are unchanged. -/
  source : NullSource hash result.mem

/-- With the empty signature and the consensus mask the encoding checks
return to the dispatch site, preserving the caller's slots and live reads. -/
theorem NullEncodingReady.checkBoth
    (h : NullEncodingReady flags hash key array last out first) (size : hash.length = 20) :
    ∃ result, NullEncoded flags hash key array last out result := by
  obtain ⟨signed, sig⟩ := h.passed size
  obtain ⟨result, pub⟩ := sig.checkKey h size
  have reads : Scan.Framed first.mem result.mem findSP 192 :=
    fun a n gap => (pub.reads a n gap).trans (sig.reads a n gap)
  refine ⟨result, ⟨first, signed, h, sig, pub⟩, by rw [← h.mem]; exact reads, ?_, ?_,
    h.source.after fun a n ext => reads a n (ext.2.storeField 3688 192 (by decide))⟩
  · exact fun j hj => (pub.kept j hj).trans ((sig.kept j hj).trans (h.saved j hj))
  apply h.stack.after
  · apply h.stack.header.after
    intro i hi
    exact reads _ _
      ((separate (by decide) (by decide) (by decide) :
        DisjointRead findSP 192 (sp + 1984#64) 24).field i _ hi)
  intro a n away
  exact reads _ _ (away _ _ (held (by decide)))

/-- Both count tests and both encoding calls leave the checker
object pointer untouched in the enclosing helper. -/
theorem NullEncoded.receiver
    (h : NullEncoded flags hash key array last out result)
    (b : NullBuiltPush flags hash key array origin start t done last)
    (writes : FindWrites last.mem out.mem) :
    readLE result.mem helperSP 8 = 0x4800 := by
  rw [h.reads _ _ (separate (by decide) (by decide) (by decide)),
    writes _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
  exact b.pushed.mode.1

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
