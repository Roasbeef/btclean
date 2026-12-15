import BtcLean.Impl.ISA.X86.ExecuteFindCompared

/-!
  # The x86-64 bounds for a retained interval

  Checked claims:
  * The scan stores the current cursor and change flag after
    both source slice checks.
  * Appending the bytes from cut to cursor fits the original
    allocation, so the measured code skips growth.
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

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {idx n : Nat} {flag : Word}

variable {cut len : Nat}

/-- The input index and change flag are saved across the copy. -/
def findBefore (m : Memory) (sp : Word) (idx : Nat) (flag : Word) : Memory :=
  storeLE 8 (storeLE 1 m (sp + 55) flag) (sp + 80) (word idx)

/-- The source mask retains the cut except at the end, when the
computed length is zero and the program pointer itself is used. -/
theorem findSource (bound : cut ≤ 25) :
    (word cut - 25).sshiftRight 63 &&& word cut = word (if cut < 25 then cut else 0) := by
  rcases bound.eq_or_lt with eq | lt
  · subst cut
    rfl
  rw [ite_eq_left lt, findOffset lt]

/-- The actual retained interval fits in the unfilled suffix of the
destination, so the growth call is not reached. -/
theorem findRoom (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (read : UserSpan p.readable sp 160) (write : UserSpan p.writable sp 120)
    (top : r 4 = sp + 8) (cursor : r 1 = word idx) (prev : r 2 = word cut)
    (size : r 3 = 25) (length : r 6 = word len) (bit : r 7 = flag)
    (cap : readLE m (sp + 152#64) 8 = 25)
    (script : readLE (findBefore m sp idx flag) (sp + 136#64) 8 = 0x9000)
    (room : len ≤ cut) (before : cut ≤ idx) (bound : idx ≤ 25) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 153, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + 286 ∧ t.mem = findBefore m sp idx flag ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 0 = r 0 ∧ t.regs 2 = 0x9000 + word (if cut < 25 then cut else 0) ∧
      t.regs 3 = 25 ∧ t.regs 6 = word len ∧ t.regs 9 = word (idx - cut) ∧
      t.regs 10 = word (len + (idx - cut))) := by
  have safe := missesText write ex
  have add (x : Word) : x + 0 = x := BitVec.add_zero x
  have index : (word idx).toNat = idx := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have start : (word cut).toNat = cut := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have gap : word idx - word cut = word (idx - cut) := by
    have sum : word idx = word (idx - cut) + word cut := by
      rw [word, word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel before]
    rw [sum, BitVec.add_sub_cancel]
  have total : word (idx - cut) + word len = word (len + (idx - cut)) := by
    rw [word, word, word, ← BitVec.ofNat_add, Nat.add_comm]
  have fit : (word (len + (idx - cut))).toNat ≤ 25 := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  x86_block mapped
  simp only [top, cursor, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, cap, index]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by simp; omega)]
  x86_block mapped
  simp only [prev, cursor, index, start]
  rw [ite_eq_right (by
    rcases before.eq_or_lt with h | h
    · subst idx; simp
    simp [h])]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, bit]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 1 flag (safe.storeField 55 1 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, cursor]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (word idx) (safe.storeField 80 8 (by decide))
  x86_block m2
  unfold findBefore at script
  simp only [top, zeroAdd, add, BitVec.add_assoc, BitVec.reduceAdd, cursor, prev,
    length, size, gap, total, findSource (before.trans bound)]
  erw [script]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by simp; omega)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl,
    rfl, BitVec.add_comm _ _, size, length, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
