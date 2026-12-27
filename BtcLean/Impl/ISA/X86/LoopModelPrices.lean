import BtcLean.Impl.ISA.GoHeapGuarded
import BtcLean.Impl.ISA.X86.LoopPrices
import BtcLean.Impl.ISA.X86.ModelMultisig

/-!
  # The heap that one opcode takes in the example on x86-64

  Checked claims:
  * For every script of at most 10,000 bytes and every transaction in range, one
    opcode takes at most 1 GiB from the heap.
  * In a tapscript of any length an opcode without a signature takes at most 1 MiB, if each new
    word for the open conditionals pays 40 bytes.
  * Every memory with that much room has a valid assertion cache.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.ISA.Loop (Job)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.X86.Loop (Fees Prices)
open BtcLean.Serialize

/-- The heap of the example. A memory without a valid assertion cache has no
room. -/
noncomputable def heap : GoHeap := arena.heap.guarded writerAssert permissions

/-- What the library of the example takes at most: 32 bytes for a digest. The
calls use no stack. -/
def fees : Fees := ⟨0, 32, 0, 32, 0, 0, 32⟩

private theorem charge_le (n : Nat) : heap.charge n ≤ n + 7 := by
  change 8 * ((n + 7) / 8) ≤ _
  omega

private theorem removal_same {sigs : List (List UInt8)} : ∀ {script : List UInt8},
    Multisig.removalCost heap script sigs = Multisig.removalCost arena.heap script sigs := by
  induction sigs with
  | nil => exact rfl
  | cons sig rest ih =>
    intro script
    rw [Multisig.removalCost, Multisig.removalCost, ih]
    rfl

private theorem multisig_same {c : Call} {script : List UInt8} {m : Memory} :
    Multisig.multisigCost heap 0 (DoubleHash.cost heap 32) 0 32 c script m =
      Multisig.multisigCost arena.heap 0 (DoubleHash.cost arena.heap 32) 0 32 c script m := by
  rw [Multisig.multisigCost, Multisig.multisigCost, removal_same]
  rfl

/-- One opcode takes at most 1 GiB, also when a call of the library may use `d` bytes of the
stack. -/
theorem prices_at (d : Nat) {j : Job} {tx : TxBody} (heapAt : j.H = heap)
    (perms : j.p = permissions)
    (limits : Spend.TxLimits tx)
    (body : ∀ I m, j.extra I m → Spend.TxRead.body m (j.pl.vm + 8) = tx)
    (small : j.ctx.script.length ≤ 10000) (deep : 2200 + d ≤ j.need)
    (rich : 2 ^ 30 ≤ j.fee) : Prices j ⟨d, 32, 0, 32, 0, 0, 32⟩ where
  deep := deep
  words n k few wide more le := by
    rw [heapAt]
    have := charge_le 24
    have := charge_le (8 * k)
    omega
  small n le := by
    rw [heapAt]
    have := charge_le 24
    have := charge_le 1
    have := charge_le n
    omega
  digest := by
    rw [heapAt]
    have := charge_le 32
    have := charge_le 20
    change _ + 32 ≤ _
    omega
  checkSig _ v m key sig extra short := by
    rw [heapAt]
    have cost := cost_small (cur := ISA.Loop.cursor j v)
      (q := CheckSigLoop.entryArgs j key sig) (body _ _ extra) limits small short
    exact le_trans cost ((by norm_num : 2 ^ 25 ≤ 2 ^ 30).trans rich)
  witness _ := by
    rw [heapAt]
    change OpCheckSig.segwitCost heap 0 32 0 0 ≤ _
    simp only [OpCheckSig.segwitCost, OpCheckSig.witnessCost, SegwitVerify.charge,
      SegwitHash.cost, SegwitHash.hashing, Segwit.total, SigParse.parseCost]
    have := charge_le 24
    have := charge_le 1
    have := charge_le 32
    have := charge_le 120
    have := charge_le 8
    have := charge_le 4
    omega
  operands _ n m le few := by
    rw [heapAt]
    have := charge_le (24 * n)
    have := charge_le (8 * m)
    have := charge_le 24
    have := Nat.mul_le_mul (le.trans few) (charge_le 32)
    unfold ISA.Multisig.operandCost
    omega
  checkMultiSig _ I m c k extra vm keys sigs short := by
    rw [heapAt]
    refine (multisig_same.le.trans (multisig_small (vm ▸ body _ _ extra) limits (by decide) ?_ short
      ⟨keys, sigs⟩)).trans rich
    exact (List.length_drop ▸ Nat.sub_le _ _).trans small
  cached m room := by
    rw [heapAt] at room ⊢
    rw [perms]
    exact GoHeap.guarded_cached (lt_of_lt_of_le (lt_of_lt_of_le (by decide) rich) room)

/-- One opcode of a tapscript takes at most 1 MiB, apart from the signature checks and the new words
for the open conditionals. -/
theorem prices_tap (d : Nat) {j : Job} (heapAt : j.H = heap) (perms : j.p = permissions)
    (tap : j.ctx.sigVersion = .tapscript) (grow : j.grow = 40) (deep : 2200 + d ≤ j.need)
    (rich : 2 ^ 20 ≤ j.fee) : Prices j ⟨d, 32, 0, 32, 0, 0, 32⟩ where
  deep := deep
  words n k few wide more le := by
    rw [heapAt, Job.growth, ite_eq_left tap, grow]
    have := charge_le 24
    have := charge_le (8 * k)
    omega
  small n le := by
    rw [heapAt]
    have := charge_le 24
    have := charge_le 1
    have := charge_le n
    omega
  digest := by
    rw [heapAt]
    have := charge_le 32
    have := charge_le 20
    change _ + 32 ≤ _
    omega
  checkSig base := by
    rw [tap] at base
    cases base
  witness native := by
    rw [tap] at native
    cases native
  operands plain := absurd tap plain
  checkMultiSig plain := absurd tap plain
  cached m room := by
    rw [heapAt] at room ⊢
    rw [perms]
    exact GoHeap.guarded_cached (lt_of_lt_of_le (lt_of_lt_of_le (by decide) rich) room)

/-- One opcode takes at most 1 GiB. -/
theorem prices {j : Job} {tx : TxBody} (heapAt : j.H = heap) (perms : j.p = permissions)
    (limits : Spend.TxLimits tx)
    (body : ∀ I m, j.extra I m → Spend.TxRead.body m (j.pl.vm + 8) = tx)
    (small : j.ctx.script.length ≤ 10000) (deep : 2200 ≤ j.need) (rich : 2 ^ 30 ≤ j.fee) :
    Prices j fees :=
  prices_at 0 heapAt perms limits body small deep rich

end BtcLean.Impl.ISA.X86.Model
