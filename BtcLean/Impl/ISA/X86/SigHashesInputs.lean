import BtcLean.Impl.ISA.Spend.BodyAlignedKept
import BtcLean.Impl.ISA.X86.SigHashesAmountsRun
import BtcLean.Impl.ISA.X86.SigHashesCalls
import BtcLean.Impl.ISA.X86.SigHashesOutputsRun
import BtcLean.Impl.ISA.X86.SigHashesPrevOutsRun
import BtcLean.Impl.ISA.X86.SigHashesScanRun
import BtcLean.Impl.ISA.X86.SigHashesScriptsRun
import BtcLean.Impl.ISA.X86.SigHashesSequenceRun

/-!
  # The arguments of newTxSigHashes on x86-64

  newTxSigHashes gets a transaction and the outputs that it spends. This module
  states what the caller supplies and what the environment supplies. Both stay
  valid while the function runs, so each call of a hash function can start at
  the current memory.

  Checked claims:
  * The arguments and the decoded transaction stay the same while the function
    runs.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Serialize

/-- The transaction at `tx`, and the slice of `len` pointers at `ptr` to the
outputs `outs` that it spends. Each hashed message has at most `most` bytes. -/
structure Inputs (p : Permissions) (I : Word → Prop) (start : Memory) (tx ptr len : Word)
    (outs : List TxOut) (most : Nat) : Prop where
  /-- The transaction. -/
  whole : Wire.Tx p I start tx
  /-- Its parts are aligned. -/
  lined : TxRead.Aligned start tx
  /-- The spent outputs. -/
  spent : SpentTable (fun x => p.readable x ∧ I x) start ptr outs most
  /-- There is one for each input. -/
  size : outs.length = TxRead.count start (tx + 8)
  /-- The caller passes their number. -/
  len : len = word outs.length
  /-- The bytes of the outputs. -/
  outputs : (encodeElems (TxRead.body start tx).outputs.val).length ≤ most
  /-- The bytes of the outpoints. -/
  points : (encodeElems (points start tx)).length ≤ most
  /-- The bytes of the sequence numbers. -/
  numbers : (encodeElems (numbers start tx)).length ≤ most
  /-- The bytes of the spent amounts. -/
  amounts : (encodeElems (outs.map TxOut.value)).length ≤ most
  /-- The bytes of the spent scripts. -/
  scripts : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ most

variable {p : Permissions} {H : GoHeap} {A : StackArea} {g tx ptr len : Word} {most : Nat}
  {I : Word → Prop} {start m : Memory} {outs : List TxOut}

namespace Inputs

/-- The transaction that the function reads. -/
theorem same (h : Inputs p I start tx ptr len outs most) (f : GoFrame p H A g I start m) :
    TxRead.body m tx = TxRead.body start tx :=
  h.whole.spans.body fun x mem => f.same x mem.2

/-- The number of inputs. -/
theorem inputCount (h : Inputs p I start tx ptr len outs most) (f : GoFrame p H A g I start m) :
    TxRead.count m (tx + 8) = TxRead.count start (tx + 8) := by
  rw [← TxRead.body_inputs, h.same f, TxRead.body_inputs]

/-- The number of outputs. -/
theorem outputCount (h : Inputs p I start tx ptr len outs most) (f : GoFrame p H A g I start m) :
    TxRead.count m (tx + 32) = TxRead.count start (tx + 32) := by
  rw [← TxRead.body_outputs, h.same f, TxRead.body_outputs]

/-- The arguments stay valid. -/
theorem now (h : Inputs p I start tx ptr len outs most) (f : GoFrame p H A g I start m) :
    Inputs p I m tx ptr len outs most := by
  have same : ∀ x, p.readable x ∧ I x → m x = start x := fun x mem => f.same x mem.2
  have body := h.same f
  refine ⟨⟨h.whole.spans.kept same, h.whole.full.kept same h.whole.spans, ?_⟩,
    h.lined.kept same h.whole.spans, h.spent.kept fun x mem => ⟨mem, same x mem⟩, ?_, h.len,
    ?_, ?_, ?_, h.amounts, h.scripts⟩
  · rw [body]
    exact h.whole.short
  · rw [h.inputCount f]
    exact h.size
  all_goals
    first
    | unfold SigHashes.points
    | unfold SigHashes.numbers
    | skip
    rw [body]
  exacts [h.outputs, h.points, h.numbers]

/-- The scan reads a part of the arguments. -/
theorem scan (h : Inputs p I start tx ptr len outs most) :
    ScanInputs p I start tx ptr len outs most :=
  ⟨h.whole.spans, h.whole.inputs, h.spent, h.size, h.len⟩

end Inputs

end BtcLean.Impl.ISA.X86.SigHashes
