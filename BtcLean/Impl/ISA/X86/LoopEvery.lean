import BtcLean.Impl.ISA.X86.LoopElse
import BtcLean.Impl.ISA.X86.LoopPushNumber
import BtcLean.Impl.ISA.X86.LoopObligations
import BtcLean.Impl.ISA.X86.LoopSeparatorRun

/-!
  # Every opcode in btcd's x86-64 dispatcher

  Checked claim: if the function proofs hold, then the dispatcher does what the
  Script rule says for each of the 256 opcode bytes.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (Opcode)

private theorem sorted : ∀ i : Fin 256,
    (Opcode.ofByte (UInt8.ofNat i)).isDisabled = true ∨ i.1 ≤ 78 ∨ i.1 = 79 ∨
      (81 ≤ i.1 ∧ i.1 ≤ 96) ∨
      UInt8.ofNat i ∈ [(97 : UInt8), 176, 179, 180, 181, 182, 183, 184, 185] ∨ i.1 = 103 ∨
      i.1 = 104 ∨ i.1 = 105 ∨ i.1 = 106 ∨ i.1 = 116 ∨ i.1 = 119 ∨ i.1 = 125 ∨ i.1 = 171 ∨
      187 ≤ i.1 ∨ UInt8.ofNat i ∈ [(80 : UInt8), 98, 101, 102, 137, 138] ∨
      (∃ e ∈ opcodeSites, e.1 = i.1) ∨ ∃ e ∈ stackSites, e.1 = i.1 := by decide +kernel

variable {j : Job} {lib : Library} {d : Nat}

/-- The dispatcher does what the Script rule says for every opcode. -/
theorem dispatch_every (h : Obligations j lib d) (op : UInt8) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  have one {n : Nat} (small : n < 256) (eq : op.toNat = n) : op = UInt8.ofNat n := by
    rw [← eq, UInt8.ofNat_toNat]
  have which := sorted ⟨op.toNat, op.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at which
  have deep : 8 + d ≤ (j.under 8).need := by
    have := h.deep
    change 8 + d ≤ j.need + 8
    omega
  rcases which with off | low | eq | mid | mem | eq | eq | eq | eq | eq | eq | eq | eq | high |
    mem | ⟨⟨n, off, k, fn⟩, mem, eq⟩ | ⟨⟨n, k, off, fn⟩, mem, eq⟩
  · rintro v s rfl entered
    have := entered.given.enabled
    rw [off] at this
    cases this
  · exact dispatch_data (j := j.under 8) h.known (fun I m x => (h.push I m x).quiet) low
  · exact one (by decide) eq ▸ dispatch_negative h.known h.push h.deep h.number
  · exact dispatch_small h.known h.push h.deep h.number mid.1 mid.2
  · exact dispatch_nop (j := j.under 8) h.known mem
  · exact one (by decide) eq ▸ dispatch_else (j := j.under 8) h.known h.error deep h.message
  · exact one (by decide) eq ▸ dispatch_endif (j := j.under 8) h.known h.error deep h.message
  · exact one (by decide) eq ▸ dispatch_verify h.known h.verify
  · exact one (by decide) eq ▸ dispatch_return (j := j.under 8) h.known h.error deep h.message
  · exact one (by decide) eq ▸ dispatch_depth h.known h.push h.deep h.number
  · exact one (by decide) eq ▸ dispatch_nip h.known h.nip
  · exact one (by decide) eq ▸ dispatch_tuck h.known h.tuck
  · exact one (by decide) eq ▸ dispatch_separator (j := j.under 8) h.known
  · exact dispatch_invalid (j := j.under 8) h.known h.error deep h.message high
  · exact dispatch_reserved (j := j.under 8) h.known h.error deep h.message mem
  · dsimp only at eq
    subst eq
    exact dispatch_opcode h.known mem (h.calls _ _ _ _ mem)
  · dsimp only at eq
    subst eq
    exact dispatch_stack h.known mem (h.methods _ _ _ _ mem)

end BtcLean.Impl.ISA.X86.Loop
