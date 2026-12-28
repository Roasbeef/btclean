import BtcLean.Impl.ISA.RV64.Chain.Model.Called
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsBlock

/-!
  # A call of any btcd function in the simple program

  The caller of a function has filled the registers with its arguments. The
  inputs of the function are bytes at a fixed address. The theorems about the
  layout of these bytes give the assumptions of the function.

  Checked claims:
  * `given_called`, `exists_called`, `exists_call`: for all registers and all inputs there is
    a memory from which the function can start.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The memory and the inputs with which a function can start are those of the layout for its
bytes. -/
theorem given_called {serve : Word → State → State} (debug : serve 0x2bd950#64 = silent)
    (info : serve 0x2bda40#64 = silent) (l : List (BitVec 8)) (small : l.length ≤ 0x100000)
    (r : Nat → Word) {spill depth calls : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : calls ≤ 0x400) :
    ∃ q : Nat → Word, (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → q k = r k) ∧
      Called (given (parts l.toArray)) q (first (parts l.toArray)) l spill depth calls
        (program serve) := by
  have small' : l.toArray.size ≤ 0x100000 := by simpa using small
  have free {x : Word} (hit : Hits (BitVec.ofNat 64 (0x0f001000 + l.length), 0x1000) x) :=
    behind_free small' (x := x) (by simpa using hit)
  have stack : 0x20000000 + (0x1000 + depth) ≤ 0x28000000 := by omega
  have room : calls * 0x10000 ≤ 0x8000000 := by omega
  refine ⟨fun k => if k = 1 then 0#64 else if k = 2 then 0x28000000#64 else if k = 27 then
      0x0f000000#64 else r k, fun k one two thread => ?_,
    jumps_linked small', work_linked small', header_linked small', sizes_linked small',
    time_linked small', context_linked small', checkpoint_linked small', accept_linked small',
    index_linked small', view_linked small', lock_linked small', best_linked small',
    types_loaded small', logTypes_loaded small', logger debug small', infoLogger info small',
    fourValuesType_loaded small',
    nodePointerType_loaded small', flushClosureType_loaded small', listType_constant small',
    elementType_constant small', spentOutputType_loaded small', switchTypes_loaded small',
    updateMethod_loaded small', viewMethod_loaded small',
    tables_loaded small', globals_loaded small',
    start_ready (images_fit small') guard_mem (show (0 : Word).toNat % 2 = 0 by decide) rfl
      ⟨stack, show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩ ?_
      (by simp) (List.pairwise_singleton _ _) room,
    fun n le => start_ready_of (images_fit small') guard_mem
      (show (0 : Word).toNat % 2 = 0 by decide) rfl
      ⟨stack, show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩ ?_
      (by simp) ?_ room,
    ⟨⟨show 0x28000008 % 8 = 0 by decide, ?_, fun _ _ => trivial⟩, ?_, fun i lt => ?_⟩,
    Holds.input_bytes small, fun x hit => Pinned.lookup_other
      (Bool.eq_false_iff.mpr (free hit).2.2), fun even n le => ⟨⟨?_, ?_, fun _ _ => trivial⟩, ?_,
        fun i lt => (free (hits_offset (lt.trans_le le))).1⟩⟩
  · dsimp only
    rw [ite_eq_right one, ite_eq_right two, ite_eq_right thread]
  · intro s mem
    obtain rfl := List.mem_singleton.mp mem
    change 0x28000000 ≤ 0x28000008 ∧ 0x28000008 + spill ≤ 0x30000000
    omega
  · intro s mem x hit
    rcases List.mem_cons.mp mem with rfl | mem
    · have hit : (x - 0x28000008#64).toNat < spill := hit
      left
      change 0x28000000 ≤ x.toNat ∧ _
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
  · change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  all_goals
    dsimp only
    rw [BitVec.toNat_ofNat]
    omega

/-- The function has `spill` bytes for its arguments, `depth` bytes of stack
besides that of the library, and the cost of `calls` library calls. The program has a logger. -/
theorem exists_called {serve : Word → State → State} (debug : serve 0x2bd950#64 = silent)
    (info : serve 0x2bda40#64 = silent) (l : List (BitVec 8)) (small : l.length ≤ 0x100000)
    (r : Nat → Word) {spill depth calls : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : calls ≤ 0x400) :
    ∃ (S : Given) (q : Nat → Word) (m : Memory),
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → q k = r k) ∧
        Called S q m l spill depth calls (program serve) :=
  ⟨_, (given_called debug info l small r words deep cheap).imp fun _ h => ⟨_, h⟩⟩

/-- The same for the simple program. -/
theorem exists_call (l : List (BitVec 8)) (small : l.length ≤ 0x100000) (r : Nat → Word)
    {spill depth calls : Nat} (words : spill ≤ 0x1000) (deep : depth ≤ 0x100000)
    (cheap : calls ≤ 0x400) :
    ∃ (S : Given) (q : Nat → Word) (m : Memory),
      (∀ k, k ≠ 1 → k ≠ 2 → k ≠ 27 → q k = r k) ∧ Called S q m l spill depth calls :=
  exists_called rfl rfl l small r words deep cheap

end BtcLean.Impl.ISA.RV64.Chain.Model
