import BtcLean.Impl.ISA.RV64.EngineWitnessLegacyHashEntry
import BtcLean.Impl.ISA.RV64.ExecuteSigningSelect

/-!
  # The selected legacy digest path on RV64

  Checked claims:
  * The selected index and actual output count decide the signed
    comparison under SINGLE.
  * The method either reaches the constant allocation or continues
    to the ordinary script-processing block.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Script

set_option maxRecDepth 32768

variable {i : Nat} {sig h bytes : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v : State} {offset : Word}

/-- The digest helper's measured frame begins below the base verifier. -/
def signingSP : Word := removalSP - 240

/-- The checked state at either branch of the output count test. -/
structure SigningCut (u v : State) (offset : Word) : Prop where
  /-- The real instructions reach this branch. -/
  trace : CheckedTrace permissions u v
  /-- This is the first instruction of the selected path. -/
  pc : v.pc = btcdRV64CalcSignatureHashBase + offset
  /-- The stack and goroutine are the caller's. -/
  caller : v.regs 2 = signingSP ∧ v.regs 27 = u.regs 27
  /-- Only the six saved fields were written. -/
  mem : v.mem = signingSaved u.mem signingSP u.regs
  /-- All three measured script words remain in registers. -/
  script : v.regs 10 = u.regs 10 ∧ v.regs 11 = u.regs 11 ∧ v.regs 12 = u.regs 12

/-- All protected external bytes remain available to either branch. -/
theorem SigningCut.kept (cut : SigningCut u v offset) :
    Core.Heap.Preserved live old 296 u.mem v.mem := by
  rw [cut.mem]
  exact fun _ _ held gap => signingSaved_frame _ _ (outside (by decide) (by decide) held gap)

/-- The reached output count and index are small enough for the actual
signed comparison. Only a missing SINGLE output selects offset 84. -/
theorem LegacyHashAt.branch (entry : LegacyHashAt m body i h bytes method j t u) :
    ∃ v, SigningCut u v (if Sighash.isSingle method.toUInt32 = true ∧
      body.outputs.val.length ≤ i then 84 else 116) := by
  have code := entry.code
  obtain ⟨a, run, pc, sp, g, mem, mode, ptr, len, cap, vm, idx⟩ :=
    signingSave (r := u.regs) (sp := signingSP) code.1 code.2.1
      (separate (by decide) (by decide +kernel) (by decide +kernel))
      (writable (by decide) (by decide)) (by decide) (entry.caller.1.trans (by decide))
      (by rw [entry.caller.2]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [entry.caller.2, entry.guard, entry.caller.1]; decide)
  rw [← entry.pc] at run
  have frame : Framed u.mem a.mem signingSP 296 := by rw [mem]; exact signingSaved_frame
  have kept : Core.Heap.Preserved live old 296 u.mem a.mem :=
    fun _ _ held gap => frame _ _ (outside (by decide) (by decide) held gap)
  have loaded := code.after kept
  have outputs : readLE a.mem (a.regs 14 + 40) 8 = word body.outputs.val.length := by
    rw [vm, frame]
    · exact entry.outputs
    rw [entry.args.2.1]
    exact separate (by decide) (by decide) (by decide)
  rw [entry.args.1] at mode
  obtain ⟨v, test, target, stack, thread, same, data, size, room⟩ :=
    signingSelect (r := a.regs) loaded.1 loaded.2.1 mode
      (by rw [vm, entry.args.2.1]; exact ⟨by decide, readable (by decide)⟩)
      outputs (idx.trans entry.args.2.2)
      (entry.tx.valid.trans_le (entry.tx.limits.inputs.trans (by decide)))
      (entry.tx.limits.outputs.trans_lt (by decide))
  rw [← pc] at test
  exact ⟨v, run.trans test, target, ⟨stack.trans sp, thread.trans g⟩,
    same.trans mem, data.trans ptr, size.trans len, room.trans cap⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
