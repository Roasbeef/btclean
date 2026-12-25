import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.SignatureImages
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigSave

/-!
  # The RV64 empty-signature branch

  The legacy checks read the original flags and witness state. The
  zero signature length then selects the direct false-result path.

  Checked claims:
  * The handler calls the key encoding check with the original key.
  * An empty signature bypasses the signature constructor and parser.
  * A nil answer of the check leads to the push of false.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}

/-- With no witness context, an empty signature reaches the direct
false-result branch with the original receiver and frame. -/
theorem selectEmptySignature {w : Bool} {bits : Word}
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (engine : r 16 = vm) (access : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (program : Route w vm m) (flags : readLE m (vm + 0) 4 = bits)
    (clear : bits &&& 1048576 = 0)
    (taproot : readLE m (vm + 424) 8 = 0) (empty : r 11 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 108, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2368 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 16 = vm ∧ t.mem = m) := by
  have last (q : Nat → Word) (keep : SignatureRegs r q) :
      CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 310, q, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2368 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.regs 16 = vm ∧ t.mem = m) := by
    obtain ⟨k2, k27, k16, k10, k11, k12⟩ := keep
    have engine_ := k16.trans engine
    rv_block mapped
    rw [engine_]
    refine ⟨Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
    rw [taproot, ite_eq_right (by decide)]
    rv_block mapped
    rw [ite_eq_left (by rw [beq_iff_eq]; exact k11 ▸ empty)]
    exact ⟨_, .refl, rfl, k2, k27, engine_, rfl⟩
  rv_block mapped
  rw [engine]
  refine ⟨Spend.rvSlot access align (by decide) (by decide) (by decide), ?_⟩
  cases w with
  | true =>
    rw [ite_eq_left (by rw [bne_iff_ne]; exact program.1)]
    exact last _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | false =>
    rw [show readLE m (vm + 392) 8 = 0 from program, ite_eq_right (by decide)]
    rv_block mapped
    rw [engine]
    refine ⟨?_, ?_⟩
    · simpa using Spend.rvSlot (off := 0) (n := 4) access align (by decide) (by decide)
        (by decide)
    have flags : readLE m vm 4 = bits := by simpa using flags
    rw [flags, ite_eq_left (by rw [beq_iff_eq]; exact clear)]
    exact last _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The direct call reloads the public key from its three spill
slots and installs the return link to the nil test. -/
theorem callEmptyEncoding
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (top : r 2 = sp) (read : Span p.readable sp 1056) (align : sp.toNat % 8 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2368, r, m⟩ (fun t =>
      t.pc = btcdRV64CheckPubKeyEncodingBase ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 2380 ∧
      t.regs 10 = r 16 ∧ t.regs 11 = readLE m (sp + 424) 8 ∧
      t.regs 12 = readLE m (sp + 368) 8 ∧ t.regs 13 = readLE m (sp + 400) 8 ∧
      t.mem = m) := by
  rv_block mapped
  rw [top]
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot read align (by decide) (by decide) (by decide),
    _, .refl, rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A nil answer of the key encoding check leads to the push of false. -/
theorem passEmptyEncoding
    (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (nil : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeCheckSigBase + 2380, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeCheckSigBase + 2384 ∧ t.regs 2 = r 2 ∧
      t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
