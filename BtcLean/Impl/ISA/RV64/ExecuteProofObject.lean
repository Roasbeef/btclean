import BtcLean.Impl.ISA.RV64.ExecuteProofBranch

/-!
  # RV64 CHECKSIG writes the true item

  Checked claims:
  * The returned one-byte allocation receives one before the stack update.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The guarded byte store targets the actual allocation. The receiver
is reloaded only after the store, and x5 carries length and capacity. -/
theorem proofByte (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (safe : DisjointRead (r 10) 1 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (write : DataAccess p.writable (r 10) 1)
    (recv : DataAccess p.readable (r 2 + 1096) 8)
    (gap : DisjointRead (r 10) 1 (r 2 + 1096) 8) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2184, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2196 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 5 = 1 ∧ t.regs 16 = readLE m (r 2 + 1096) 8 ∧
      t.mem = storeLE 1 m (r 10) 1) := by
  rv_block mapped
  refine ⟨write, ?_⟩
  have next := mapped.afterStore 1 1 safe
  rv_block next 2196
  rw [gap.read_store]
  exact ⟨recv, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
