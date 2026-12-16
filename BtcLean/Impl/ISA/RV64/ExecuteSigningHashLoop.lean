import BtcLean.Impl.ISA.RV64.ExecuteSigningHashClear

/-!
  # The cursor test after each group of stores

  Checked claims:
  * The driver clears one more word. Its actual end pointer selects
    the allocation path exactly at 32 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private theorem arrive {start stop : State} {post : State → Prop}
    (path : CheckedTrace p start stop) (rest : CheckedArrives p stop post) :
    CheckedArrives p start post := by
  obtain ⟨t, path', done⟩ := rest
  exact ⟨t, path.trans path', done⟩

private theorem packed (n : Nat) (fits : n ≤ 8) (m : Memory) (a : Word) :
    shaClearBytes m a n = storeLE n m a 0 := by
  induction n with
  | zero =>
    funext x
    simp [shaClearBytes, storeLE]
  | succ n ih =>
    rw [shaClearBytes, ih (by omega)]
    exact clear_adjacent _ _ n 1 (by omega)

/-- Clearing a group and following the guard either advances the
cursor to the next group or exits after the fourth. -/
theorem driverRound {n : Nat}
    (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (safe : DisjointRead sp 32 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (write : Span p.writable sp 32) (aligned : sp.toNat % 8 = 0)
    (cursor : r 5 = sp + word n) (stop : r 6 = sp + 32) (fits : n + 8 ≤ 32) (ok : n % 8 = 0) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 40, r, storeLE n m sp 0⟩ (fun t =>
      t.pc = (if n + 8 = 32 then btcdRV64DoubleHashRawBase + 78 else
        btcdRV64DoubleHashRawBase + 40) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 5 = sp + word (n + 8) ∧
      t.regs 6 = sp + 32 ∧ t.mem = storeLE (n + 8) m sp 0) := by
  have gap : DisjointRead sp n _ _ := fun j hj => (by omega : n ≤ 32).trans (safe j hj)
  have curr := mapped.afterStore n 0 gap
  have total : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have part := Spend.rvSlot (off := word n) (n := 8) write aligned
    (by rwa [total]) (by decide) (by rwa [total])
  obtain ⟨z, path, pc, regs, mem⟩ := driverClear curr ex (safe.storeField n 8 fits)
    part.2 part.1 cursor
  rw [packed _ (by decide), clear_adjacent _ _ _ _ (by omega)] at mem
  have last : DisjointRead sp (n + 8) _ _ := fun j hj => fits.trans (safe j hj)
  have img := mapped.afterStore (n + 8) 0 last
  refine arrive path ?_
  cases z
  dsimp at pc regs mem
  subst_vars
  rv_block img
  have step : BitVec.ofNat 64 n + 8#64 = word (n + 8) := by
    exact (BitVec.ofNat_add ..).symm
  simp only [put, stop, BitVec.reduceAdd, step]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, stop, rfl⟩
  have same : sp + 32 = sp + word (n + 8) ↔ n + 8 = 32 := by
    rw [add_right_inj]
    constructor
    · intro h
      have v := congrArg BitVec.toNat h
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at v
      exact v.symm
    · intro h
      rw [h]
      rfl
  simp only [bne_iff_ne, ne_eq, same]
  rw [ite_not]
  rfl


end BtcLean.Impl.ISA.RV64.Execute
