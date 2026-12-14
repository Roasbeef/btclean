import BtcLean.Impl.ISA.X86.ExecuteVerifierStores

/-!
  # The x86-64 base parser's checked returns

  Checked claims:
  * Both epilogues restore the saved frame and return to the same
    caller. An error copies the tag and object, while success clears them.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

variable {s t u v : State}


/-- A successful parse returns nil. The error path forwards the original interface. -/
theorem returnParser (ok : Bool)
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (read : UserSpan p.readable sp 248) (top : r 4 = sp + 8)
    (ret : readLE m (sp + 72#64) 8 = btcdAMD64NewBaseSigVerifierBase + 143) :
    RunToRet (some p)
      ⟨btcdAMD64ParseBaseSigVerifierBase + (if ok then 413 else 462), r, f, m, fs⟩
      (fun t => t.pc = btcdAMD64NewBaseSigVerifierBase + 143 ∧ t.regs 4 = sp + 80 ∧
        t.regs 5 = readLE m (sp + 64) 8 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
        t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
        t.regs 0 = (if ok then 0 else r 3) ∧ t.regs 3 = (if ok then 0 else r 1)) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
        btcdAMD64ParseBaseSigVerifier.size) := Need.some.mpr ex
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    x86_block code
    simp only [top, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
      by rw [ret]; decide, ret, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
