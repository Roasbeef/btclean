import BtcLean.Impl.ISA.X86.EngineWitnessSigningCut

/-!
  # The two legacy signing branches at the actual output count

  Checked claims:
  * SINGLE selects the exceptional path exactly when the selected output is absent.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The signing prologue preserves the executable, the transaction
and the original script storage. -/
theorem SigningCut.kept (atPc : SigningCut u v ptr) :
    Core.Heap.Preserved live old 296 u.mem v.mem := by
  rw [atPc.mem]
  exact fun _ _ held gap => signingSaved_frame _ _ (outside (by decide) (by decide) held gap)

/-- The selected method determines the first branch. If it is SINGLE,
the output count in the same transaction determines the second branch. -/
theorem LegacyHashAt.select (entry : LegacyHashAt m body i h bytes method j t u)
    (bounds : TxLimits body) (valid : i < body.inputs.val.length) :
    ∃ v, SigningCut u v
      (if Script.Sighash.isSingle method.toUInt32 ∧ body.outputs.val.length ≤ i then 75
        else 107) := by
  obtain ⟨a, start⟩ := entry.mode
  by_cases single : Script.Sighash.isSingle method.toUInt32 = true
  · simp only [single, ite_true, true_and] at start ⊢
    obtain ⟨addr, index⟩ := entry.call.args.2
    have arg := start.args.1.trans addr
    have count : readLE a.mem (a.regs 6 + 40) 8 = word body.outputs.val.length := by
      rw [start.mem, start.args.1, signingSaved_frame]
      · exact entry.outputs
      rw [addr]
      exact separate (by decide) (by decide) (by decide)
    obtain ⟨mapped, ex, _⟩ := entry.code.after start.kept
    obtain ⟨_, v, tail, pc, mem, regs, fs⟩ :=
      signingCount (f := a.flags) (fs := a.fsBase) (r := a.regs) mapped ex
        (by rw [arg]; exact readable (by decide)) count (start.args.2.trans index)
        (lt_of_le_of_lt bounds.outputs (by decide)) (lt_of_lt_of_le valid
          (bounds.inputs.trans (by decide)))
    rw [← start.pc] at tail
    exact ⟨v, start.trace.trans tail, pc, by rw [regs]; exact start.script,
      by rw [regs]; exact start.args, by rw [regs, fs]; exact start.caller, mem.trans start.mem⟩
  rw [ite_eq_right single] at start
  rw [ite_eq_right (fun both => single both.1)]
  exact ⟨a, start⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
