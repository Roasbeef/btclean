import BtcLean.Impl.ISA.RV64.ExecuteDupEntry

/-!
  # Reading the top slice in RV64 DupN

  The iteration compares signed 32-bit indexes before the unsigned
  address check. The current depth also selects the next free slot.

  Checked claims:
  * DupN reads the last occupied slice at depths one through 1,000.
  * Its capacity check takes the direct append branch when space remains.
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
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index value : Word} {step u w : State}

/-- The top item passes both bounds checks. The iterator reads
the pointer, length and capacity of that item without changing memory. -/
theorem dupRead (bound : d + 1 ≤ 1000)
    (mapped : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (ex : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (data : Span p.readable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (ptr : r 10 = vm) (one : r 11 = 1) (copies : r 5 = 1)
    (header : SliceAt m vm main (word (d + 1)) capacity)
    (elem : SliceAt m (StackPush.slot main d) value len cap) :
    CheckedArrives p ⟨btcdRV64DupNBase + 126, r, m⟩ (fun t =>
      t.pc = btcdRV64DupNBase + 250 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = 1 ∧ t.regs 12 = 0 ∧ t.regs 8 = 24 ∧
      t.regs 7 = value ∧ t.regs 9 = len ∧ t.regs 6 = cap ∧ t.mem = m) := by
  have basePtr : readLE m vm 8 = main := by simpa using header.1
  have first : readLE m (StackPush.slot main d) 8 = value := by simpa using elem.1
  rv_block mapped
  rw [ptr, header.2.1, copies, extend_small (by omega), word_signed (by omega)]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by change ¬ decide (((d + 1 : Nat) : Int) ≤ 0) = true; simp)]
  rv_block mapped
  have idx : word (d + 1) + -1 = word d := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    simp [word]
  have check : (word d).toNat < (word (d + 1)).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  have zero : ((0#64).truncate 32).signExtend 64 = 0 := by decide
  simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.reduceNeg,
    zero, BitVec.sub_zero]
  rw [ite_eq_right (by
    change ¬ decide ((word (d + 1)).toNat ≤ (word (d + 1) + -1).toNat) = true
    rw [idx]
    simpa using check)]
  rv_block mapped
  simp only [ptr, basePtr, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, ← BitVec.add_assoc]
  rw [slotAddress main d]
  refine ⟨?_, ?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 8) (by decide) (by decide) (by decide)
  · simpa using Spend.rvSlot data aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  iterate 2 refine ⟨Spend.rvSlot data aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, one, rfl, rfl, first, elem.2.1, elem.2.2, rfl⟩

/-- When the live backing array has space the new depth fits
and the runtime growth call is skipped. -/
theorem dupRoom (mapped : Mapped btcdRV64DupNBase btcdRV64DupN m)
    (ex : TextAccess p btcdRV64DupNBase btcdRV64DupN.size)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (ok : r 12 = 0)
    (header : SliceAt m vm main (word d) (word n)) (space : d < n) (bound : n < 2 ^ 63) :
    CheckedArrives p ⟨btcdRV64DupNBase + 250, r, m⟩ (fun t =>
      t.pc = btcdRV64DupNBase + 348 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = r 11 ∧ t.regs 15 = word (d + 1) ∧ t.regs 16 = main ∧
      t.regs 8 = r 8 ∧ t.regs 7 = r 7 ∧ t.regs 9 = r 9 ∧ t.regs 6 = r 6 ∧ t.mem = m) := by
  have data : readLE m vm 8 = main := by simpa using header.1
  have plus : word d + 1 = word (d + 1) := by rw [word, word, BitVec.ofNat_add]; rfl
  have fits : (word (d + 1)).toNat ≤ (word n).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, data, header.2.1, header.2.2, plus, ite_eq_left (decide_eq_true fits)]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 8) (by decide) (by decide) (by decide)
  exact ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, rfl, ptr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
