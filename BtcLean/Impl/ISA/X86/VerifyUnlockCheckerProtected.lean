import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerKey

/-!
  # Original x86-64 operands during the signature copy

  The checker writes below the helper return address. The copy
  service writes outside the entire live set, including both input
  vectors, the reader and the four-slot array.

  Checked claims:
  * Writes in the child frame preserve all checker inputs.
  * Preserving the live bytes preserves the complete checker inputs.
  * Payload slot four has space for every bounded signature.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open VerifyWitness (sp)
open Core.StackItems (regionSpan headersOfReads)

/-- The new signature copy fits outside every surviving region, even
if the intervening calls used the third and fourth payload slots. -/
theorem copySpace (early : Earlier live [(ptr, signature), (address, key)])
    (slots : array = headers 4) (bound : signature.length ≤ 520) :
    StackCopy.DataAllocation (survivors signature key ptr address array)
      permissions (payload 4) signature.length := by
  rw [slots]
  have room := (early.reserve (cap := 20) (by decide)).array (count := 4) (by decide)
  apply Core.SequencePool.Reserved.payloadFresh _ access (by decide) bound
  intro a inside
  have fits := room a inside
  simp only [List.length_cons, List.length_nil] at fits
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Writes in the helper's child area leave the checker arguments,
processed script and both vectors intact. -/
theorem CheckerData.child (h : CheckerData hash signature key array ptr address m)
    (frame : Scan.Framed m heap findScratch 288) (size : hash.length = 20)
    (bound : signature.length ≤ 520) : CheckerData hash signature key array ptr address heap :=
  h.after (fun a n safe _ => frame a n safe) size bound

/-- A call preserving the surviving byte set preserves all copied
operands, script bytes, control fields and their original source. -/
theorem CheckerData.survives (h : CheckerData hash signature key array ptr address m)
    (keep : Keeps (survivors signature key ptr address array) m heap)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    CheckerData hash signature key array ptr address heap := by
  have same {a : Word} {n : Nat} (area : Span live a n) :
      readLE heap a n = readLE m a n := keep.read (survivorSpan area)
  refine ⟨h.source.after (fun _ _ gap => same gap.1.1), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨contents, owned, slots⟩ := h.stack.storage
    refine ⟨h.stack.nonempty, h.stack.fits, h.stack.header.after ?_,
      contents.after (headersOfReads ?_) (owned.kept ?_), owned, slots⟩
    · intro i hi
      exact same ((held (a := sp + 1984#64) (n := 24) (by decide)).field i _ hi)
    · intro i n fit
      have header : Span (survivors signature key ptr address array) array 96 :=
        regionSpan _ slots.2.2.2.1.le
      exact keep.read (header.field i n (fit.trans (by simp)))
    exact fun a old => keep a (.inl (old.imp_left Or.inl))
  · unfold Core.Storage
    rw [same (held (a := scriptCode + 28) (n := 4) (by decide)),
      same (held (a := scriptCode) (n := 8) (by decide))]
    exact h.storage
  · apply h.script.after
    intro i hi
    rw [Spend.keyHashDeletion_length size bound] at hi
    exact keep _ ((survivorSpan (held (a := scriptCode) (n := 25) (by decide))).2 i (by omega))
  · rw [same (held (a := helperSP) (n := 8) (by decide)),
      same (held (a := helperSP + 44) (n := 4) (by decide))]
    exact h.mode
  rw [same (held (a := sp + 178) (n := 1) (by decide))]
  exact h.initial

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
