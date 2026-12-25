import BtcLean.Impl.ISA.RV64.ExecuteWorldMoves
import BtcLean.Impl.ISA.RV64.ScriptHashLock

/-!
  # The opcode loop with a longer script list on RV64

  Step copies the script list to a new array when it adds the redeem script.

  Checked claims:
  * The premises of the loop hold for the new array.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {m : Memory}
  {old g vm pair main arr : Word} {depth n : Nat}

private theorem bytewise {a b : Word} {n k : Nat}
    (h : ∀ i, i < k → DisjointRead a n (b + word i) 1) : DisjointRead a n b k := fun i hi => by
  have := h i hi 0 Nat.one_pos
  rwa [show b + word i + BitVec.ofNat 64 0 = b + word i from BitVec.add_zero _] at this

/-- The loop does not use the list itself, only its place. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.World.list
    (w : World p H I m old g vm pair main depth)
    (own : GoOwned p H ⟨base old, depth, 392⟩ I arr n m) (le : 48 ≤ n)
    (miss : DisjointRead arr n main (24 * 1003)) :
    World p H I m old g vm arr main depth := by
  have quiet (i : Nat) (hi : i < 48) := area_quiet w.frame.held w.deep (own.off.2 i (by omega))
  have clear : NewEngine.Clear old arr 48 :=
    ⟨bytewise fun i hi => (quiet i hi).1.1, bytewise fun i hi => (quiet i hi).1.2.1,
      bytewise fun i hi => (quiet i hi).1.2.2⟩
  have away : DisjointRead (dispatchBase old) 136 arr 48 := bytewise fun i hi j hj =>
    Nat.le_trans (by decide) ((quiet i hi).2 j hj)
  refine { w with env := { w.env with
    held := ⟨w.env.held.engine, ⟨⟨w.env.held.items.1.1, w.env.held.items.1.2.1, ?_⟩,
      w.env.held.items.2⟩⟩
    clearPair := clear
    away := away } }
  have old_ := w.env.held.items.1.2.2
  refine ⟨old_.1, fun i hi both => ?_⟩
  rcases both with rest | ⟨j, hj, same⟩
  · exact old_.2 i hi (.inl rest)
  have gap := miss.flip j (by omega)
  rw [← same, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at gap
  have := Nat.mod_le i (2 ^ 64)
  omega

end BtcLean.Impl.ISA.RV64.ScriptHash
