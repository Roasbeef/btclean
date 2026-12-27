import BtcLean.Impl.ISA.X86.Chain.Model.Called

/-!
  # A call of btcd's header functions in the simple program on x86-64

  The caller of a function has filled the registers with its arguments. The
  inputs of the function are bytes at a fixed address. The theorems about the
  layout of these bytes give the assumptions of the function.

  Checked claims:
  * `exists_call`: for all registers and all inputs there is a memory from
    which the function can start.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain.Model (first given)
open BtcLean.Impl.ISA.RV64.Go (Given separate_of)
open BtcLean.Impl.ISA.Symbolic
open Go Wide

/-- The registers that a caller sets in a fixed way: the stack pointer, the goroutine,
the two halves of XMM15 and the control flags. -/
def fixedRegisters : List Nat := [4, 14, 46, 47, 48]

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack
besides that of the library, and the cost of `calls` library calls. -/
theorem exists_call (l : List (BitVec 8)) (small : l.length ≤ 0x100000) (r : Nat → Word)
    {spill depth calls : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : calls ≤ 0x400) :
    ∃ (S : Given) (q : Nat → Word) (m : Memory),
      (∀ k, k ∉ fixedRegisters → q k = r k) ∧ Called S q m l spill depth calls := by
  have small' : l.toArray.size ≤ 0x100000 := by simpa using small
  have free {x : Word} (hit : Hits (BitVec.ofNat 64 (0x0f001000 + l.length), 0x1000) x) :=
    behind_free small' (x := x) (by simpa using hit)
  have stack : 0x20000000 + (0x1000 + depth) ≤ 0x28000000 := by omega
  have room : calls * 0x10000 ≤ 0x8000000 := by omega
  refine ⟨given (parts l.toArray),
    fun k => if k = 4 then 0x28000000#64 else if k = 14 then 0x0f000000#64 else
      if k = 46 ∨ k = 47 ∨ k = 48 then 0#64 else r k, first (parts l.toArray), fun k other => ?_,
    code_linked small', types_loaded small', logTypes_loaded small', logger rfl small',
    infoLogger rfl small', fourValuesType_loaded small', nodePointerType_loaded small',
    flushClosureType_loaded small', updateMethod_loaded small', tables_loaded small',
    globals_loaded small',
    fun n le => start_ready (images_fit small') guard_mem
      (show (0#64).getLsbD 0 = false by decide) ⟨rfl, rfl⟩ rfl
      ⟨stack, show 0x28000000 + 8 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩ ?_
      (by simp) ?_ room,
    (low_small ?_).owned ⟨⟨show 0x28000008 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩, ?_,
      fun i lt => ?_⟩,
    input_holds small, fun _ => inputs_low small'⟩
  · simp only [fixedRegisters, List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    dsimp only
    rw [ite_eq_right other.1, ite_eq_right other.2.1, ite_eq_right (by tauto)]
  · intro s mem x hit
    rcases List.mem_cons.mp mem with rfl | mem
    · have hit : (x - 0x28000008#64).toNat < spill := hit
      left
      change 0x28000000 + 8 ≤ x.toNat ∧ _
      bv_omega
    · obtain rfl := List.mem_singleton.mp mem
      exact .inr (free (lt_of_lt_of_le hit le))
  · refine separate_of (List.pairwise_pair.mpr fun x hit other => ?_) (by simp [Away])
    have := free (lt_of_lt_of_le other le)
    have hit : (x - 0x28000008#64).toNat < spill := hit
    bv_omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x28000008 + spill ≤ _
    omega
  · change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

end BtcLean.Impl.ISA.X86.Chain.Model
