import BtcLean.Impl.ISA.RV64.Chain.CopyBytes
import BtcLean.Impl.ISA.RV64.Chain.ReadToken
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Regs
import BtcLean.Impl.ISA.RV64.Chain.RedeemSigOps.Saved

/-!
# The end of the redeem script walk

The loop of `CScript::GetSigOpCount(const CScript&)` compares its cursor with
the end of the script that spends. The script keeps up to 28 bytes inside its
object and more bytes in a block, so the function computes the end in two ways.

Checked claims:

* `redeemDirect`, `redeemBlock`: both ways go to the end test, which leaves the
  loop exactly when no byte is left.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d s : Word} {c : Nat} {lock sig rest data : List UInt8} {m mid heap : Memory}

/-- The end of the bytes in front tells whether there are any. -/
theorem walk_empty (room : ptr.toNat + rest.length < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 rest.length).toNat ≤ ptr.toNat ↔ rest = [] := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, ← List.length_eq_zero_iff]
  omega

/-- The size of contents in a block. -/
theorem size_word {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 (n + 29) + 18446744073709551587#64)) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 29 + 18446744073709551587#64 = 0#64 by decide, BitVec.add_zero]
  exact sext_word small

/-- The next place in the loop: the end of the script or the next token. -/
def RedeemNext (cell stop : Word) (r : Nat → Word) (rest : List UInt8) (heap : Memory)
    (t : State) : Prop :=
  t.pc = (if rest = [] then coreRV64RedeemSigOpCountBase + 136#64
    else coreRV64RedeemSigOpCountBase + 98#64) ∧
    t.regs 11 = stop ∧ RedeemRegs cell r t.regs ∧ t.mem = heap

set_option maxRecDepth 65536 in
/-- The end of a script with its bytes inside the object. -/
theorem redeemDirect {n : Nat} (code : Linked p CoreConnectRV64.image heap)
    (regs : RedeemRegs cell r u) (u14 : u 14 = ptr) (u15 : u 15 = BitVec.ofNat 64 n)
    (short : n ≤ 28) (stop : r 11 + BitVec.ofNat 64 n = ptr + BitVec.ofNat 64 rest.length)
    (room : ptr.toNat + rest.length < 2 ^ 64) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 86#64, u, heap⟩
      (RedeemNext cell (r 11 + BitVec.ofNat 64 n) r rest heap) := by
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, kept⟩ := regs
  have code' := code .redeemSigOpCount
  rv_run code' 98 136
  rw [up_down (by omega), stop]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_left ((walk_empty room).mp yes)]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_right fun empty => no ((walk_empty room).mpr empty)]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact

set_option maxRecDepth 65536 in
/-- The end of a script with its bytes in a block. -/
theorem redeemBlock {n : Nat} (code : Linked p CoreConnectRV64.image heap)
    (object : Shown p.readable 8 (r 11, 32))
    (regs : RedeemRegs cell r u) (u14 : u 14 = ptr) (u15 : u 15 = BitVec.ofNat 64 (n + 29))
    (small : n < 2 ^ 30) (block : readLE heap (r 11) 8 = s)
    (stop : s + BitVec.ofNat 64 n = ptr + BitVec.ofNat 64 rest.length)
    (room : ptr.toNat + rest.length < 2 ^ 64) :
    Leads p lib ⟨coreRV64RedeemSigOpCountBase + 126#64, u, heap⟩
      (RedeemNext cell (s + BitVec.ofNat 64 n) r rest heap) := by
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, kept⟩ := regs
  have code' := code .redeemSigOpCount
  rv_run code' 98 136
  rw [size_word (by omega), stop]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_right fun empty => Nat.not_le.mpr yes ((walk_empty room).mpr empty)]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact
  · refine .done ⟨?_, by rv_fact, ?_, rfl⟩
    · rw [ite_eq_left ((walk_empty room).mp (Nat.not_lt.mp no))]
      rfl
    · constructor <;> (try dsimp only) <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
