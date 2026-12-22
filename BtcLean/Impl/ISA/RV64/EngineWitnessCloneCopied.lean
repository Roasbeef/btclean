import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReturnFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessCloneOutputProgress
import BtcLean.Impl.ISA.Spend.TxCopySigning

/-!
  # Both copied arrays at the signing continuation

  Checked claims:
  * All inputs and outputs retain their original order and fields.
  * The original transaction and the selected script remain available
    through the signing caller's saved arguments after the checked RET.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {y z j s w : State} {h sig : List UInt8} {input : TxIn} {signature key : Script.Token}

/-- The return leaves the array slots and pointed-to records untouched. -/
theorem CloneReturn.arrays (entry : CloneAt body i method ptr code t c)
    (full : CloneOutput body i c.mem body.outputs.val.length w)
    (mem : y.mem = w.mem) (ret : CloneReturn body y z) :
    TxCopy.Prefix c.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
      body.inputs.val.length z.mem ∧
    TxCopy.Prefix c.mem TxFixture.outputPtr TxCopy.outputTable TxCopy.outputRows 32
      body.outputs.val.length z.mem := by
  have change := ret.frame
  rw [mem] at change
  have apart {a : Word} {n : Nat} (hi : a.toNat + n ≤ 2 ^ 64)
      (lo : (cloneSP + 72).toNat + 64 ≤ a.toNat) :
      DisjointRead (cloneSP + 72) 64 a n := separate (by decide) hi (.inl lo)
  refine ⟨full.inputs.after change (apart ?_ (by decide)) (apart ?_ (by decide)),
    full.done.after change (apart ?_ (by decide)) (apart ?_ (by decide))⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 8 entry.tx.limits.inputs) _).trans
      (by decide)
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 96 entry.tx.limits.inputs) _).trans
      (by decide)
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 8 entry.tx.limits.outputs) _).trans
      (by decide)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 32 entry.tx.limits.outputs) _).trans
    (by decide)

/-- A copy with its actual source, checked return, preserved script,
and both arrays ready for the signing method's next stores. -/
structure CloneCopied (body : TxBody) (i : Nat) (method : UInt8) (ptr : Word)
    (code : List UInt8) (c y z : State) : Prop where
  /-- The helper has returned to the signing caller. -/
  exit : CloneReturn body y z
  /-- All four allocator stacks and both copy loops respect the caller frame. -/
  kept : CloneFrame c.mem z.mem
  /-- The signing method still has its selected input, method, link and script slots. -/
  slots : CloneSlots ptr code.length i method z.mem
  /-- These are the actual signing script bytes at the retained address. -/
  program : ∀ k (hk : k < code.length), z.mem (ptr + word k) = code[k].toBitVec
  /-- All original scripts and records remain at their source addresses. -/
  origin : TxFixture.BodyAt z.mem (window 0 + 8) i body
  /-- Each input is still an unmodified copy before the two edits. -/
  inputs : TxCopy.InputPass z.mem body i ptr code.length 0 0
  /-- All outputs point to complete copies in their original order. -/
  outputs : ∀ k (lt : k < body.outputs.val.length),
    readLE z.mem (TxCopy.outputTable + word (8 * k)) 8 = TxCopy.outputRows + word (32 * k) ∧
    TxRecord.OutputAt z.mem (TxCopy.outputRows + word (32 * k))
      (TxFixture.outputScript body k) body.outputs.val[k]

/-- The returned clone keeps both transaction arrays from this signing layout. -/
theorem CloneOutput.copiedOfLayout {source : Memory}
    (entry : CloneAt body i method (u.regs 10) code t c)
    (exit : StripReturned (u.regs 10) code v t) (cut : SigningCut u v 116)
    (site : LegacyHashAt source body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (layout : SigningLayout source body i input sig h)
    (full : CloneOutput body i c.mem body.outputs.val.length w)
    (loc : y.pc = btcdRV64ShallowCopyTxBase + 628) (regs : y.regs = w.regs)
    (mem : y.mem = w.mem) : ∃ z, CloneCopied body i method (u.regs 10) code c y z := by
  obtain ⟨z, ret⟩ := full.deliver entry loc regs mem
  have initial : CloneFrame c.mem y.mem := mem.symm ▸ full.kept
  have keep := initial.trans ret.kept
  obtain ⟨ins, outs⟩ := ret.arrays entry full mem
  exact ⟨z, ret, keep, keep.slots entry, keep.program entry site.extent.1 exit.view.size.2,
    keep.bodyAtOfLayout entry exit cut site selected script layout, ins.beginInputs entry.tx _ _,
    fun _ lt => outs.output entry.tx lt lt⟩

/-- The caller sees the measured transaction, both copied arrays and
the original script through the same checked return. -/
theorem CloneOutput.copied (entry : CloneAt body i method (u.regs 10) code t c)
    (exit : StripReturned (u.regs 10) code v t) (cut : SigningCut u v 116)
    (site : LegacyHashAt (verifierMemory body i input sig h) body i h signature.data method j s u)
    (selected : body.inputs.val[i]? = some input) (script : input.scriptSig.code.val = sig)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (full : CloneOutput body i c.mem body.outputs.val.length w)
    (loc : y.pc = btcdRV64ShallowCopyTxBase + 628) (regs : y.regs = w.regs)
    (mem : y.mem = w.mem) : ∃ z, CloneCopied body i method (u.regs 10) code c y z := by
  exact CloneOutput.copiedOfLayout entry exit cut site selected script
    (.fixture site.tx unlock size input) full loc regs mem

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
