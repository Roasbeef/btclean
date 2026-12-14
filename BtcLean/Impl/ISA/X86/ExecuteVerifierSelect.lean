import BtcLean.Impl.ISA.X86.ExecuteParseResult

/-!
  # The x86-64 parse result in the base verifier

  Checked claims:
  * The actual parser error tag selects the record builder or the error return.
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


/-- The error tag alone determines whether the caller looks up the active script. -/
theorem selectRecord
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 118, r, f, m, fs⟩ (fun t =>
      t.regs = r ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.pc = if r 3 = 0 then btcdAMD64ParseBaseSigVerifierBase + 127
        else btcdAMD64ParseBaseSigVerifierBase + 423) := by
  x86_block code
  by_cases eq : r 3 = 0
  · rw [ite_eq_left eq, ite_eq_right (by rw [eq]; decide)]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right eq, ite_eq_left (by simpa using eq)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
