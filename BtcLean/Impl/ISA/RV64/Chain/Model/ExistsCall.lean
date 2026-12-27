import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsBlock

/-!
  # A call of any btcd function in the simple program

  The caller of a function has filled the registers with its arguments. The
  inputs of the function are bytes at a fixed address. The theorems about the
  layout of these bytes give the assumptions of the function.

  Checked claims:
  * `exists_call`: for all registers and all inputs there is a memory from
    which the function can start.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack
besides that of the library, and the cost of `calls` library calls. -/
theorem exists_call (l : List (BitVec 8)) (small : l.length ≤ 0x100000) (r : Nat → Word)
    {spill depth calls : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : calls ≤ 0x400) :
    ∃ (S : Given) (q : Nat → Word) (m : Memory),
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → q k = r k) ∧
      Linked simple.p BtcdJumpsRV64.image m ∧ Linked simple.p BtcdWorkRV64.image m ∧
      Linked simple.p BtcdHeaderRV64.image m ∧ BtcdTypes S ∧
      Ready simple S q m [(q 2 + 8#64, spill)] [] (simple.deep + depth) (calls * simple.fee) ∧
      Owned simple.p.readable simple.p.writable 8 (q 2 + 8#64, spill) ∧
      Holds S 0x0f001000 l := by
  have small' : l.toArray.size ≤ 0x100000 := by simpa using small
  refine ⟨given (parts l.toArray),
    fun k => if k = 1 then 0#64 else if k = 2 then 0x28000000#64 else if k = 27 then
      0x0f000000#64 else r k, first (parts l.toArray), fun k one two thread => ?_,
    jumps_linked small', work_linked small', header_linked small', types_loaded small',
    start_ready (images_fit small') guard_mem (show (0 : Word).toNat % 2 = 0 by decide) rfl
      ⟨?_, show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩ ?_
      (by simp) ?_,
    ⟨⟨show 0x28000008 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩, ?_, fun i lt => ?_⟩,
    Holds.input_bytes small⟩
  · dsimp only
    rw [ite_eq_right one, ite_eq_right two, ite_eq_right thread]
  · change 0x20000000 + (0x1000 + depth) ≤ 0x28000000
    omega
  · intro s mem
    obtain rfl := List.mem_singleton.mp mem
    change 0x28000000 ≤ 0x28000008 ∧ 0x28000008 + spill ≤ 0x30000000
    omega
  · change calls * 0x10000 ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x10000000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.RV64.Chain.Model
