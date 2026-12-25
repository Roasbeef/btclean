import BtcLean.Impl.ISA.RV64.LoopElse
import BtcLean.Impl.ISA.RV64.LoopNop
import BtcLean.Impl.ISA.RV64.LoopObligations
import BtcLean.Impl.ISA.RV64.LoopSeparatorRun

/-!
  # Every opcode in btcd's RV64 dispatcher

  Checked claim: if the function proofs hold, then the dispatcher does what the
  Script rule says for each of the 256 opcode bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Opcode)

private theorem sorted : ∀ i : Fin 256,
    (Opcode.ofByte (UInt8.ofNat i)).isDisabled = true ∨ i.1 ≤ 78 ∨ i.1 = 79 ∨
      (81 ≤ i.1 ∧ i.1 ≤ 96) ∨ i.1 = 97 ∨ i.1 = 103 ∨ i.1 = 104 ∨ i.1 = 105 ∨ i.1 = 106 ∨
      i.1 = 116 ∨ i.1 = 119 ∨ i.1 = 125 ∨ i.1 = 171 ∨ (i.1 = 176 ∨ 179 ≤ i.1 ∧ i.1 ≤ 185) ∨
      187 ≤ i.1 ∨ UInt8.ofNat i ∈ [(80 : UInt8), 98, 101, 102, 137, 138] ∨
      (∃ e ∈ opcodeSites, e.1 = i.1) ∨ ∃ e ∈ stackSites, e.1 = i.1 := by decide +kernel

variable {j : Job} {lib : Library}

/-- The dispatcher does what the Script rule says for every opcode. -/
theorem dispatch_every (h : Obligations j lib) (op : UInt8) :
    Runs (j.under 104) lib btcdRV64DispatchOpcodeBase dispatchArgs op := by
  have one {n : Nat} (small : n < 256) (eq : op.toNat = n) : op = UInt8.ofNat n := by
    rw [← eq, UInt8.ofNat_toNat]
  have which := sorted ⟨op.toNat, op.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at which
  have fee24 : j.H.charge 24 ≤ j.fee := by
    have := h.message 0 (by decide)
    omega
  rcases which with off | low | eq | mid | eq | eq | eq | eq | eq | eq | eq | eq | eq | nop | high |
    mem | ⟨⟨n, off, fn⟩, mem, eq⟩ | ⟨⟨n, k, off, fn⟩, mem, eq⟩
  · rintro v s rfl entered
    have := entered.given.enabled
    rw [off] at this
    cases this
  · exact dispatch_data h.known h.barrier low
  · exact one (by decide) eq ▸ dispatch_negative h.known h.push h.deep h.number
  · exact dispatch_small h.known h.push h.deep h.number mid.1 mid.2
  · exact one (by decide) eq ▸ dispatch_nop h.known
  · exact one (by decide) eq ▸ dispatch_else h.known h.error h.message
  · exact one (by decide) eq ▸ dispatch_endif h.known h.error h.message
  · exact one (by decide) eq ▸ dispatch_verify h.known h.verify
  · exact one (by decide) eq ▸ dispatch_return h.known h.error fee24
  · exact one (by decide) eq ▸ dispatch_depth h.known h.push h.deep h.number
  · exact one (by decide) eq ▸ dispatch_nip h.known h.nip
  · exact one (by decide) eq ▸ dispatch_tuck h.known h.tuck
  · exact one (by decide) eq ▸ dispatch_separator h.known
  · exact dispatch_upgradable h.known (nop.imp (one (by decide)) id)
  · exact dispatch_invalid h.known h.error h.message high
  · exact dispatch_reserved h.known h.error h.message mem
  · dsimp only at eq
    subst eq
    exact dispatch_opcode h.known mem (h.calls _ _ _ mem)
  · dsimp only at eq
    subst eq
    exact dispatch_stack h.known mem (h.methods _ _ _ _ mem)

end BtcLean.Impl.ISA.RV64.Loop
