import BtcLean.Impl.ISA.RV64.ExecuteWireDigestRun

/-!
  # The RV64 digest copy setups and linked returns

  Checked claims:
  * The measured pointers bracket the 32-byte transfers.
  * The linked exits restore the two enclosing frames and return the signer slice.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer

variable {site src dst g : Word} {i : Nat}

/-- The first copy goes from the one-shot result to the temporary. -/
theorem driverFirst
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 192, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 202 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 8 = r 2 + 8 ∧ t.regs 7 = r 2 + 64 ∧ t.regs 6 = r 2 + 8 + word 32 ∧
      t.mem = m) := by
  rv_block mapped 202
  exact ⟨_, .refl, by repeat' constructor⟩

/-- The second copy goes from the temporary into the caller's output area. -/
theorem driverLast
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 274, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 284 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 8 = r 2 + 64 ∧ t.regs 7 = r 2 + 112 ∧ t.regs 6 = r 2 + 64 + word 32 ∧
      t.mem = m) := by
  rv_block mapped 284
  exact ⟨_, .refl, by repeat' constructor⟩

/-- The driver restores its saved return address and adds back 104 bytes. -/
theorem driverExit
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = btcdRV64CalcSignatureHashBase + 502) :
    RunToRet (some p) ⟨btcdRV64DoubleHashRawBase + 356, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 502 ∧ t.mem = m ∧
      t.regs 2 = r 2 + 104 ∧ t.regs 27 = r 27) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64DoubleHashRawBase
      btcdRV64DoubleHashRaw.size) := Need.some.mpr ex
  rv_block mapped
  rw [saved]
  exact ⟨read, by decide, trivial⟩

/-- The signer reloads the allocated pointer before the final copy. -/
theorem signerStart
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (read : DataAccess p.readable (r 2 + 232) 8) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + 502, r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + 512 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 7 = r 2 + 8 ∧ t.regs 10 = readLE m (r 2 + 232) 8 ∧
      t.regs 6 = r 2 + 8 + word 32 ∧ t.mem = m) := by
  rv_block mapped 512
  exact ⟨read, _, .refl, by repeat' constructor⟩

/-- The verifier receives the actual result pointer, size and capacity
when the signer returns through its saved link. -/
theorem signerExit
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (result : DataAccess p.readable (r 2 + 232) 8)
    (read : DataAccess p.readable (r 2) 8)
    (saved : readLE m (r 2) 8 = btcdRV64BaseSigVerifierVerifyBase + 76) :
    RunToRet (some p) ⟨btcdRV64CalcSignatureHashBase + 584, r, m⟩ (fun t =>
      t.pc = btcdRV64BaseSigVerifierVerifyBase + 76 ∧ t.mem = m ∧
      t.regs 2 = r 2 + 240 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = readLE m (r 2 + 232) 8 ∧ t.regs 11 = 32 ∧ t.regs 12 = 32) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64CalcSignatureHashBase
      btcdRV64CalcSignatureHash.size) := Need.some.mpr ex
  rv_block mapped
  rw [saved]
  exact ⟨result, read, by decide, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
