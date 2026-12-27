import BtcLean.Impl.ISA.RV64.ExecutePushFinish

/-!
  # Loading the top stack slot in RV64 nipN.

  PopBool passes stack-relative index zero to nipN. The current
  stack depth determines the address of the last occupied slot.

  Checked claims:
  * Positive depth through 1,000 admits the zero index.
  * The linked load returns all three words from that slot and
    decreases the live depth by one.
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

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}

variable {buf value size : Word}

private theorem remaining (d : Nat) : word (d + 1) + -1 = word d := by
  rw [word, BitVec.ofNat_add, BitVec.add_assoc]
  simp [word]

/-- Index zero is valid whenever there are between one and
1,000 occupied slots. All earlier entries remain present. -/
theorem nipIndexAt (bound : d + 1 ≤ 2 ^ 31)
    (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (ptr : r 10 = vm) (zero : r 11 = 0) (one : readLE m (vm + 8) 8 = word (d + 1)) :
    CheckedArrives p ⟨btcdRV64NipNBase + 38, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase + 120 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = vm ∧ t.regs 11 = 0 ∧ t.regs 12 = word (d + 1) ∧ t.mem = m) := by
  rv_block mapped
  rw [ptr, zero]
  refine ⟨?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 1) (by decide) (by decide) (by decide)
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [ptr, one]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  rw [remaining, extend_small (by omega), word_signed (by omega),
    ite_eq_left (by change decide ((0 : Int) ≤ ↑d) = true; simp)]
  exact ⟨_, .refl, rfl, rfl, rfl, ptr, zero, rfl, rfl⟩

/-- The callee takes the index-zero branch, retrieves the actual
top slice and stores the depth of the remaining prefix. -/
theorem nipLoadAt (bound : d + 1 ≤ 2 ^ 31)
    (mapped : Mapped btcdRV64NipNBase btcdRV64NipN m)
    (ex : TextAccess p btcdRV64NipNBase btcdRV64NipN.size)
    (read : Span p.readable vm 24) (align : vm.toNat % 8 = 0)
    (write : DataAccess p.writable (vm + 8) 8)
    (data : Span p.readable (StackPush.slot main d) 24)
    (aligned : (StackPush.slot main d).toNat % 8 = 0)
    (ptr : r 10 = vm) (zero : r 11 = 0) (one : r 12 = word (d + 1))
    (basePtr : readLE m vm 8 = main) (elem : SliceAt m (StackPush.slot main d) value len cap) :
    CheckedArrives p ⟨btcdRV64NipNBase + 120, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase + 174 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 16 = value ∧ t.regs 17 = len ∧ t.regs 15 = cap ∧
      t.mem = storeLE 8 m (vm + 8) (word d)) := by
  have first : readLE m (StackPush.slot main d) 8 = value := by simpa using elem.1
  rv_block mapped
  have index : word (d + 1) - ((0#64).truncate 32).signExtend 64 = word (d + 1) := by simp
  have check : (word d).toNat < (word (d + 1)).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [zero, one, ite_eq_right (by
    rw [show word (d + 1) - ((0 : Word).truncate 32).signExtend 64 =
        word (d + 1) from index, remaining]
    simpa using check)]
  rv_block mapped
  simp only [ptr, basePtr, index, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd,
    ← BitVec.add_assoc]
  rw [BitVec.mul_comm _ (24#64), slotAddress main d]
  refine ⟨?_, ?_, ?_⟩
  · simpa using Spend.rvSlot read align (off := 0) (n := 8) (by decide) (by decide) (by decide)
  · simpa using Spend.rvSlot data aligned (off := 0) (n := 8) (by decide) (by decide) (by decide)
  iterate 2 refine ⟨Spend.rvSlot data aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [ptr, one, remaining]
  exact ⟨write, _, .refl, rfl, rfl, rfl, first, elem.2.1, elem.2.2, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
