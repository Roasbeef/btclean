import BtcLean.Impl.ISA.RV64.ExecutePushReach
import BtcLean.Impl.ISA.RV64.ExecuteZeroCall

/-!
  # RV64 dispatchOpcode selects the data push branch

  Bytes 1 through 78 include direct pushes and all three PUSHDATA
  opcodes. The dispatcher selects them using the first byte of the
  record. On this branch it passes the three slice registers straight
  through the stack growth check.

  Checked claims:
  * With a nonzero opcode at most 78, the dispatcher saves the
    receiver and selects the data push.
  * A stack with spare capacity reaches the inlined depth store
    without a runtime allocation.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {sp bp vm g data : Word} {r : Nat → Word} {m heap : Memory}
  {bytes rest : List UInt8} {pos cap ordinal count : Nat} {token : Script.Token} {s t : State}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

variable {v main : Word} {d slots : Nat}

/-- Direct pushes and all PUSHDATA opcodes preserve the receiver
and slice registers on the checked route to the stack capacity test. -/
theorem selectPush (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (safe : DisjointRead sp 136 btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (write : Span p.writable sp 136) (align : sp.toNat % 8 = 0)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = v)
    (lo : 0 < v.toNat) (hi : v.toNat ≤ 78) (top : r 2 = sp) (ptr : r 10 = vm) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 242 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 10 = vm ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.mem = storeLE 8 m (sp + 112) vm) := by
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  iterate 5
    rw [ite_eq_right (by
      intro cond
      have h := of_decide_eq_true cond
      simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at h
      omega)]
    rv_block mapped
  simp only [top, ptr, store64]
  refine ⟨Spend.rvSlot write align (by decide) (by decide) (by decide), ?_⟩
  have image := mapped.afterStore 8 vm (safe.storeField 112 8 (by decide))
  rv_block image
  rw [ite_eq_left (by rw [bne_iff_ne]; intro eq; rw [eq] at lo; contradiction)]
  exact ⟨_, .refl, rfl, top, rfl, ptr, rfl, rfl, rfl, rfl⟩

/-- The live stack header gives the backing pointer and next depth.
When the next depth fits, the branch skips growslice. -/
theorem pushRoom (mapped : Mapped btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode m)
    (ex : TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
    (read : Span p.readable vm 440) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (header : SliceAt m (vm + 288) main (word d) (word slots))
    (space : d < slots) (bound : slots < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64DispatchOpcodeBase + 242, r, m⟩ (fun t =>
      t.pc = btcdRV64DispatchOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 6 = main ∧ t.regs 10 = vm ∧ t.regs 11 = word (d + 1) ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  have data : readLE m (vm + 288) 8 = main := by simpa using header.1
  have len : readLE m (vm + 296) 8 = word d := by simpa [BitVec.add_assoc] using header.2.1
  have cap : readLE m (vm + 304) 8 = word slots := by simpa [BitVec.add_assoc] using header.2.2
  have plus : word d + 1 = word (d + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  have fits : (word (d + 1)).toNat ≤ (word slots).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rv_block mapped
  simp only [ptr, data, len, cap]
  iterate 3 refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [plus, ite_eq_left (decide_eq_true fits)]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
