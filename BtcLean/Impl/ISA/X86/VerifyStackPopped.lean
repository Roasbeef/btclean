import BtcLean.Impl.ISA.X86.EvalCheckerPopKey
import BtcLean.Impl.ISA.X86.EvalCheckerPopSignature
import BtcLean.Impl.ISA.X86.VerifyStackOpcode

/-!
  # Releasing the operands of OP_CHECKSIG on x86-64

  After the helper's return the interpreter pops the key and then the
  signature. Each pop shortens the stack and frees the payload.

  Checked claims:
  * Both payloads are released, with their own sizes.
  * The array keeps its address and capacity and has no occupied slot.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (headers)
open KeyHash (flagMemory InputRelease releaseInput)
open StackItems (Items)
open Eval.Checker

variable {flags : Script.Flags} {sig pk key signature : List UInt8} {token : Script.Token}
  {items : Items} {m : Memory} {empty : Bool} {s b c z w : State} {a p q : Word}
  {capacity next k : Nat} {ok : Bool}

/-- What the two releases leave behind. The state `b` follows the second. -/
structure Popped (signature key : List UInt8) (p q : Word) (next : Nat) (w b : State) : Prop where
  /-- The key is released before the signature. -/
  path : ∃ a, InputRelease w (headers next + 24) q (coreAMD64EvalScriptBase + 13778)
    key.length 3 a ∧
    InputRelease a (headers next) p (coreAMD64EvalScriptBase + 13830) signature.length 14 b
  /-- The array has no occupied slot. -/
  header : Core.Output.Header b.mem (sp + 1984#64) (headers next) (headers next)
    (headers next + word (24 * next))
  /-- Only the pushed links and the stack's end were written. -/
  reads : ∀ a k, DisjointRead (sp - 8) 8 a k → DisjointRead (sp + 1984#64 + 8) 8 a k →
    readLE b.mem a k = readLE w.mem a k

/-- The interpreter pops the two operands after the helper's return. -/
theorem Reply.pop (h : Reply ok c w) (code : OpcodeCode w.mem) (two : 2 ≤ next)
    (few : next ≤ 2000) (nonnull : p ≠ 0 ∧ q ≠ 0)
    (main : readLE w.mem (sp + 160#64) 8 = sp + 1984#64)
    (head : Core.Output.Header w.mem (sp + 1984#64) (headers next) (headers next + 48)
      (headers next + word (24 * next)))
    (first : Core.Output.Header w.mem (headers next) p (p + word signature.length)
      (p + word signature.length))
    (second : Core.Output.Header w.mem (headers next + 24) q (q + word key.length)
      (q + word key.length)) :
    ∃ b, Popped signature key p q next w b := by
  have place := Core.SequencePool.headers_nat few
  have away {n : Nat} {x : Word} (low : x.toNat + n ≤ 0x4200000) :
      DisjointRead x n (headers next) 96 :=
    separate (by omega) (by omega) (.inl (by omega))
  have text := region_mapped code.text 13704 74
  have fetch := region_span evalEx (by decide +kernel : 13704 + 74 ≤ coreAMD64EvalScript.size)
  rw [← key_eq] at text fetch
  have run := Eval.Checker.popKey (f := w.flags) (fs := w.fsBase) text fetch rfl
    h.top h.frame.1 h.success main head second nonnull.2
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    (readable (by omega)) (away (by decide)) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13704#64 + 0 = w.pc from h.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  obtain ⟨x, one⟩ := releaseInput path edge (by decide) (by decide) h.direction h.frame.2 h.tls
    code.delete
  have keep {a : Word} {k : Nat} (low : DisjointRead (sp - 8) 8 a k)
      (slot : DisjointRead (sp + 1984#64 + 8) 8 a k) : readLE x.mem a k = readLE w.mem a k := by
    rw [one.mem, Eval.Equal.popped, low.read_store, slot.read_store]
  have code1 := code.after (heap := x.mem) fun a k hi =>
    keep (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
      (separate (by decide) (by omega) (.inl (le_trans (by decide) hi.1)))
  have inner {b : Word} {n : Nat} (low : b.toNat + n ≤ 0x4200000) {i : Nat} (fit : i + 8 ≤ 96) :
      DisjointRead b n (headers next + BitVec.ofNat 64 i) 8 := (away low).field i 8 fit
  have link : DisjointRead (sp - 8) 8 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  have head1 : Core.Output.Header x.mem (sp + 1984#64) (headers next) (headers next + 24#64)
      (headers next + word (24 * next)) := by
    rw [one.mem, Eval.Equal.popped]
    exact (head.setFinish _).after fun i hi => (link.field i 8 hi).read_store _ _
  have item1 : Core.Output.Header x.mem (headers next) p (p + word signature.length)
      (p + word signature.length) := first.after fun i hi =>
    keep (inner (by decide) (by omega)) (inner (by decide) (by omega))
  have main1 : readLE x.mem (sp + 160#64) 8 = sp + 1984#64 :=
    (keep (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans main
  have text := region_mapped code1.text 13778 52
  have fetch := region_span evalEx (by decide +kernel : 13778 + 52 ≤ coreAMD64EvalScript.size)
  rw [← signature_eq] at text fetch
  have run := Eval.Checker.popSignature (f := x.flags) (fs := x.fsBase) text fetch rfl
    one.regs.1 one.regs.2.1 one.stack main1 head1 item1 nonnull.1
    (readable (by decide)) (readable (by decide)) (writable (by decide) (by decide))
    (readable (by omega)) (away (by decide)) (writable (by decide) (by decide))
  rw [show coreAMD64EvalScriptBase + 13778#64 + 0 = x.pc from one.pc.symm] at run
  obtain ⟨_, _, path, edge⟩ := run
  obtain ⟨b, two⟩ := releaseInput path edge (by decide) (by decide) one.direction one.regs.2.2
    one.tls code1.delete
  refine ⟨b, ⟨x, one, two⟩, ?_, fun a k low slot => ?_⟩
  · rw [two.mem, Eval.Equal.popped]
    exact (head1.setFinish _).after fun i hi => (link.field i 8 hi).read_store _ _
  rw [two.mem, Eval.Equal.popped, low.read_store, slot.read_store]
  exact keep low slot

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
