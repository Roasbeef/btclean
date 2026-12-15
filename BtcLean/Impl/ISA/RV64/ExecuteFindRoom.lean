import BtcLean.Impl.ISA.RV64.ExecuteFindCompare

/-!
  # Space for the RV64 retained script prefix

  Checked claims:
  * Both cursor bounds pass for every scan interval.
  * The exact retained length fits the measured capacity.
  * A cut at the end masks the source offset to zero.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {idx : Nat} {flag ptr : Word}

variable {cut len : Nat}

/-- The linked routine saves the change bit and current cursor before copying. -/
def findBefore (m : Memory) (sp : Word) (idx : Nat) (flag : Word) : Memory :=
  storeLE 8 (storeLE 1 m (sp + 55#64) flag) (sp + 80) (word idx)

/-- The last cursor selects offset zero on the empty source interval. -/
theorem findSource (endAt : cut ≤ 25) :
    word cut &&& (word cut - 25).sshiftRight 63 = word (if cut < 25 then cut else 0) := by
  rcases endAt.eq_or_lt with eq | lt
  · subst cut
    rfl
  rw [ite_eq_left lt, findOffset lt]

/-- Both slice bounds and the destination capacity test take the
in-bounds branches for an ordered interval and retained prefix. -/
theorem findRoom (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 120 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 120) (read : Span p.readable sp 168)
    (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (cursor : r 5 = word idx) (fromAt : r 6 = word cut) (room : r 7 = 25)
    (lenAt : r 8 = word len) (bit : r 9 = flag) (cap : readLE m (sp + 144) 8 = 25)
    (program : readLE (findBefore m sp idx flag) (sp + 128) 8 = 0x9000)
    (fit : len ≤ cut) (before : cut ≤ idx) (bound : idx ≤ 25) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase + 122, r, m⟩ (fun t =>
      t.pc = btcdRV64FindAndDeleteBase + 196 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 7 = 25 ∧ t.regs 8 = word len ∧ t.regs 10 = r 10 ∧
      t.regs 6 = 0x9000 + word (if cut < 25 then cut else 0) ∧
      t.regs 13 = word (idx - cut) ∧ t.regs 16 = word (len + (idx - cut)) ∧
      t.mem = findBefore m sp idx flag) := by
  have value (x : Nat) (small : x ≤ 25) : (word x).toNat = x := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have diff : word idx - word cut = word (idx - cut) := by
    have eq : word idx = word (idx - cut) + word cut := by
      rw [word, word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel before]
    rw [eq, BitVec.add_sub_cancel]
  have total : word (idx - cut) + word len = word (len + (idx - cut)) := by
    rw [BitVec.add_comm, word, word, ← BitVec.ofNat_add]
  rv_block mapped
  rw [stack, cap, cursor]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by rw [value idx bound]; change ¬decide (25 < idx) = true; simp [bound])]
  rv_block mapped
  rw [cursor, fromAt, ite_eq_right (by rw [value idx bound, value cut (by omega)]; simp [before])]
  rv_block mapped
  simp only [stack, bit]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := mapped.afterStore 1 flag (safe.storeField 55 1 (by decide))
  rv_block first
  simp only [stack, cursor, store64]
  apply frameStore first safe write aligned (by decide) (by decide)
  intro second
  rv_block second
  unfold findBefore at program
  rw [stack, program, cursor, fromAt, diff, lenAt, total, findSource (by omega), room]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [value _ (by omega)]; simp; omega)]
  exact ⟨_, .refl, rfl, stack, rfl, room, lenAt, rfl, BitVec.add_comm _ _, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
