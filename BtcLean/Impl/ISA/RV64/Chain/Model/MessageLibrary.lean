import BtcLean.Impl.ISA.RV64.Chain.Go.MessageLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.HashLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.Take

/-!
  # Hashes of messages and growing slices in the simple library

  Checked claims:
  * `message_eq`: the function that hashes reads the message that a closure of
    btcd writes.
  * `messageLibrary`: the simple library meets the contracts that the merkle root
    needs.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open Go Wide
open BtcLean.Serialize (Codec)

/-- `DoubleHashH` writes the hash of the slice in X10 and X11. -/
noncomputable def sliceHash : State → State :=
  putHash fun s => bytesAt s.mem (s.regs 10) (s.regs 11).toNat

/-- `growslice` copies the old elements to a new array. The new capacity is the new
length. The size of an element is in the type at X14. -/
def grow (s : State) : State :=
  let n := (readLE s.mem (s.regs 14) 8).toNat
  ⟨s.regs 1, fun k => if k = 10 then next s.mem else if k = 12 then s.regs 11 else s.regs k,
    take s.mem (n * (s.regs 11).toNat) fun i =>
      if i < n * ((s.regs 11).toNat - (s.regs 13).toNat) then
        s.mem (s.regs 10 + BitVec.ofNat 64 i) else 0⟩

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
theorem messageLibrary (one : serve 0x29b8e0#64 = doubleHash)
    (two : serve 0x29b778#64 = sliceHash) (three : serve 0x7e410#64 = grow) :
    MessageLibrary (program serve) where
  doubleHash S r m l bytes ready message :=
    leads_putHash one ready (by decide) (message_eq message ready.world.still)
  doubleHashSlice S r m bytes ready size small _ value := by
    refine leads_putHash two ready (by decide) ?_
    dsimp only
    rw [size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact bytesAt_eq value
  growSlice S r m n old num cap al ready type size len _ add _ _ few some small dvd dvd' _ := by
    have eq : (readLE m (r 14) 8).toNat = n := by
      rw [read_still ready.world.still type (.head (by decide)), size, BitVec.toNat_ofNat]
      omega
    have more : (r 11).toNat = old + num := by rw [len, BitVec.toNat_ofNat]; omega
    have new : (r 13).toNat = num := by rw [add, BitVec.toNat_ofNat]; omega
    have room : 8 * ((n * (old + num) + 7) / 8) ≤ heap.room m := by
      have : 0x10000 + 4 * (n * (old + num)) ≤ heap.room m := ready.room
      omega
    have grows : Grows (r 2) [(r 2 + 8#64, 40)] (0x10000 + 4 * (n * (old + num))) m
        (grow ⟨0x7e410#64, r, m⟩).mem := by
      simp only [grow, eq, more]
      exact (take_grows room).le (by omega)
    refine leads_serve three grows.frozen (grows.returned rfl rfl
      ⟨old + num, le_rfl, by omega, len, len, ?_, ?_, fun i lt => ?_⟩)
    all_goals simp only [grow, eq, more, new, ↓reduceIte]
    · exact take_fresh room
    · exact take_owned al dvd' room
    · rw [take_byte room (lt.trans_le (Nat.mul_le_mul_left n (Nat.le_add_right old num))),
        Nat.add_sub_cancel, ite_eq_left lt]

end BtcLean.Impl.ISA.RV64.Chain.Model
