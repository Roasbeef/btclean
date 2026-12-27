import BtcLean.Impl.ISA.X86.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.HashLibrary
import BtcLean.Impl.ISA.X86.Chain.Model.Runtime

/-!
  # Hashes of messages and growing slices in the simple library on x86-64

  Checked claims:
  * `message_eq`: the function that hashes reads the message that a closure of
    btcd writes.
  * `messageLibrary`: the simple library meets the contracts that the merkle root
    needs.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Grows bytesAt bytesAt_eq heap next take take_byte
  take_grows txAt_eq)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- `DoubleHashH` writes the hash of the slice in RAX and RBX. -/
def sliceHash : State → State :=
  putHash fun s => bytesAt s.mem (s.regs 0) (s.regs 3).toNat

/-- `growslice` copies the old elements to a new array. The new capacity is the new
length. The size of an element is in the type at RSI. -/
def grow (s : State) : State :=
  let n := (readLE s.mem (s.regs 6) 8).toNat
  back s (fun k => if k = 0 then next s.mem else if k = 1 then s.regs 3 else s.regs k)
    (take s.mem (n * (s.regs 3).toNat) fun i =>
      if i < n * ((s.regs 3).toNat - (s.regs 7).toNat) then
        s.mem (s.regs 0 + BitVec.ofNat 64 i) else 0)

variable {G : Program} {S : Given} {m : Memory} {l : List (Word × Nat)} {c : Word}
  {bytes : List UInt8}

/-- The function that hashes reads the message that a closure of btcd writes. -/
theorem message_eq (h : Message G S m l c bytes) (still : Still S.I S.start m) :
    messageAt m c = bytes := by
  dsimp only [messageAt]
  cases h with
  | branches d _ code ptr size _ _ _ value =>
    simp only [code, ptr, ↓reduceIte]
    exact size ▸ bytesAt_eq value
  | raw d _ code ptr size small _ _ _ value =>
    simp only [code, ptr, size, BitVec.reduceEq, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact bytesAt_eq value
  | stripped tx code _ _ at_ =>
    simp only [code, BitVec.reduceEq, ↓reduceIte, txAt_eq at_ still]
  | boxed b d _ code ptr data size small _ _ _ _ value =>
    simp only [code, ptr, data, size, BitVec.reduceEq, ↓reduceIte, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact bytesAt_eq value
  | full tx code _ _ at_ =>
    simp only [code, BitVec.reduceEq, ↓reduceIte, txAt_eq at_ still]

variable {serve : Word → State → State}

/-- The simple library meets the contracts that the merkle root needs. -/
theorem messageLibrary (one : serve 0x751020#64 = doubleHash)
    (two : serve 0x750f60#64 = sliceHash) (three : serve 0x48aea0#64 = grow) :
    MessageLibrary (program serve) where
  doubleHash S r f m fs l bytes ready message :=
    leads_putHash one ready (by decide) (message_eq message ready.world.still)
  doubleHashSlice S r f m fs bytes ready size small _ value := by
    refine leads_putHash two ready (by decide) ?_
    dsimp only
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact bytesAt_eq value
  growSlice S r f m fs n old num cap al ready type size len _ add _ _ few some small dvd dvd'
      _ := by
    have eq : (readLE m (r 6) 8).toNat = n := by
      rw [read_still ready.world.still type (.head (by decide)), size, BitVec.toNat_ofNat]
      omega
    have more : (r 3).toNat = old + num := by rw [len, BitVec.toNat_ofNat]; omega
    have new : (r 7).toNat = num := by rw [add, BitVec.toNat_ofNat]; omega
    have room : 8 * ((n * (old + num) + 7) / 8) ≤ heap.room m := by
      have : 0x10000 + 4 * (n * (old + num)) ≤ heap.room m := ready.room
      omega
    refine leads_back (q := fun k => if k = 0 then next m else if k = 1 then r 3 else r k)
      (out := take m (n * (old + num)) fun i =>
        if i < n * old then m (r 0 + BitVec.ofNat 64 i) else 0) three
      (by simp only [grow, eq, more, new, Nat.add_sub_cancel]) ready
      ((take_grows room).le (by change _ ≤ 0x10000 + _; omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩
      ⟨old + num, le_rfl, by omega, len, len, take_fresh room, take_owned al dvd' room,
        fun i lt => ?_⟩
    exact (take_byte room (lt.trans_le (Nat.mul_le_mul_left n (Nat.le_add_right old num)))).trans
      (ite_eq_left lt)

end BtcLean.Impl.ISA.X86.Chain.Model
