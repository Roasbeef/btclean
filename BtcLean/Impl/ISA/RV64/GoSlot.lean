import BtcLean.Impl.ISA.GoFrame
import BtcLean.Impl.ISA.RV64.BlockWindow

/-!
  # Loads and stores in a Go frame on RV64

  A block addresses its frame by constant offsets from the stack pointer.
  Whether such an access is aligned and inside the frame is a decidable fact
  about the offset.

  Checked claims:
  * Every aligned offset of the frame can be read and written.
  * A permitted store leaves the running code in place.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The offsets of aligned accesses of width `n` below `top`. -/
def Slot (top : Nat) (o : Word) (n : Nat) : Prop :=
  o.toNat + n ≤ top ∧ o.toNat % n = 0 ∧ 8 % n = 0

instance instDecidableSlot (top : Nat) (o : Word) (n : Nat) : Decidable (Slot top o n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g o b pc v : Word} {I : Word → Prop}
  {start m : Memory} {n : Nat} {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop}

private theorem slot_aligned (align : a.sp.toNat % 8 = 0) (slot : Slot a.top o n) :
    (a.sp + o).toNat % n = 0 := by
  have div : n ∣ 8 := Nat.dvd_of_mod_eq_zero slot.2.2
  have wrap : n ∣ 2 ^ 64 := div.trans (by decide)
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ wrap, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (div.trans (Nat.dvd_of_mod_eq_zero align)), slot.2.1]
  simp

/-- An aligned field of the frame can be read. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.get (f : GoFrame p H a g I start m)
    (slot : Slot a.top o n) : DataAccess p.readable (a.sp + o) n := by
  refine ⟨slot_aligned f.aligned slot, ?_⟩
  have span := f.held.high (off := o.toNat) (n := n) f.held.read slot.1
  rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at span

/-- An aligned field of the frame can be written. -/
theorem _root_.BtcLean.Impl.ISA.GoFrame.grant (f : GoFrame p H a g I start m)
    (slot : Slot a.top o n) : DataAccess p.writable (a.sp + o) n := by
  refine ⟨slot_aligned f.aligned slot, ?_⟩
  have span := f.held.high (off := o.toNat) (n := n) f.held.write slot.1
  rwa [word, BitVec.ofNat_toNat, BitVec.setWidth_eq] at span

/-- Writable bytes are not executable. -/
theorem codeAway {d : Word} {k : Nat} (write : Span p.writable b n) (text : Span p.executable d k) :
    DisjointRead b n d k := by
  intro i hi
  by_contra! inside
  have bad := write.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm b, BitVec.sub_add_cancel] at bad
  exact p.protectedCode _ (text.2 i hi) bad

/-- A block that ends in a permitted store continues with its code in place. -/
theorem putCode (mapped : Mapped b code m) (ex : TextAccess p b code.size) {d : Word}
    (access : DataAccess p.writable d n)
    (run : Mapped b code (storeLE n m d v) → CheckedArrives p ⟨pc, r, storeLE n m d v⟩ post) :
    DataAccess p.writable d n ∧ CheckedArrives p ⟨pc, r, storeLE n m d v⟩ post :=
  ⟨access, run (mapped.afterStore n v (codeAway access.2 ex.2))⟩

/-- A block that starts at a known counter. -/
theorem from_pc {a : Word} {s : State} {post : State → Prop} (at_ : s.pc = a)
    (run : CheckedArrives p ⟨a, s.regs, s.mem⟩ post) : CheckedArrives p s post := by
  obtain ⟨pc, r, m⟩ := s
  obtain rfl : pc = a := at_
  exact run

/-- A four-byte store and load keep the low half of a word. -/
theorem slot_four (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = v &&& 0xffffffff := by
  have addr (i : Nat) : (a + BitVec.ofNat 64 i - a) = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  bv_decide

end BtcLean.Impl.ISA.RV64
