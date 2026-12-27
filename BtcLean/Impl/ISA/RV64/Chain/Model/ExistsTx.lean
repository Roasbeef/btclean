import BtcLean.Impl.ISA.RV64.Chain.BtcdTxSanity
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsBlock

/-!
  # The assumptions about btcd can hold for any transaction

  This module puts a transaction at the address of the inputs. The caller has
  prepared a call and passes a btcutil.Tx that points to it.

  Checked claims:
  * `exists_tx`: there are a program and a memory with this transaction that
    meet all assumptions at once.
  * `runs_txSanity`: CheckTransactionSanity returns in this program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide BlockRules

/-- A btcutil.Tx at `a` that points to the transaction behind it. -/
def txBoxBytes (a : Nat) (tx : Tx) : List (BitVec 8) := le 8 (a + 8) ++ txBytes (a + 8) tx

/-- One program and one memory meet the assumptions of a function that gets a
transaction. The layout of the transaction has at most one megabyte. -/
theorem exists_tx (tx : Tx) (small : (txBoxBytes 0x0f001000 tx).length ≤ 0x100000)
    {depth calls : Nat} (deep : depth ≤ 0x100000) (cheap : calls ≤ 0x400) :
    ∃ (G : Program) (V : SetView) (S : Given) (r : Nat → Word) (m : Memory),
      Runtime G ∧ BlockLibrary G ∧ SetLibrary G V ∧ Globals G S ∧
      Linked G.p BtcdJumpsRV64.image m ∧ Linked G.p BtcdSizesRV64.image m ∧
      Linked G.p BtcdSanityRV64.image m ∧
      Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + depth)
        (calls * G.fee + V.total (slots tx).length) ∧
      Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8) ∧
      Shown G.p.readable 8 (r 10, 8) ∧ Within S.I (r 10, 8) ∧
      TxAt G S (S.data (r 10)) tx := by
  have small' : (txBoxBytes 0x0f001000 tx).toArray.size ≤ 0x100000 := by simpa using small
  have held := Holds.input_bytes small
  have first := held.left.number (by decide) (by decide)
  have few : (slots tx).length ≤ 0x100000 := by
    simp only [txBoxBytes, txBytes, pointers, List.length_append, le_length] at small
    rw [heads_length (k := 8) fun _ _ => le_length] at small
    omega
  refine ⟨simple, sets, given (parts (txBoxBytes 0x0f001000 tx).toArray),
    fun k => if k = 2 then 0x28000000#64 else if k = 27 then 0x0f000000#64 else
      if k = 10 then input else 0#64, Model.first (parts (txBoxBytes 0x0f001000 tx).toArray),
    simple_runtime, simple_blockLibrary, simple_setLibrary, globals small', jumps_linked small',
    sizes_linked small', sanity_linked small',
    start_ready (images_fit small') guard_mem (show (0 : Word).toNat % 2 = 0 by decide) rfl
      ⟨?_, show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩
      ?_ (by simp) (List.pairwise_singleton _ _) ?_,
    ⟨⟨show 0x28000008 % 8 = 0 by decide, show 0x28000008 + 8 ≤ 2 ^ 64 by decide,
      fun _ _ => trivial⟩, show 0x28000008 + 8 ≤ 2 ^ 64 by decide, fun i lt => ?_⟩,
    held.left.shown (by decide) (by simp), held.left.within (by simp), ?_⟩
  · change 0x20000000 + (0x1000 + depth) ≤ 0x28000000
    omega
  · intro s mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨show 0x28000000 ≤ 0x28000008 by decide, show 0x28000008 + 8 ≤ 0x30000000 by decide⟩
  · change calls * 0x10000 + 56 * _ ≤ _
    omega
  · change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    dsimp only at lt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · have tx' := held.right
    rw [le_length] at tx'
    change TxAt _ _ (Btcd.RiscV.readLE _ (BitVec.ofNat 64 0x0f001000) 8) tx
    rw [first]
    exact tx'.tx tx (by decide)

/-- CheckTransactionSanity returns in this program, for each such transaction.
So its theorem says something. -/
theorem runs_txSanity (tx : Tx) (small : (txBoxBytes 0x0f001000 tx).length ≤ 0x100000)
    (size : tx.strippedSize < 2 ^ 63) :
    ∃ (G : Program) (V : SetView) (r : Nat → Word) (m : Memory),
      Leads G.p G.lib ⟨btcdRV64TxSanityBase, r, m⟩
        (Returned G ⟨btcdRV64TxSanityBase, r, m⟩ [(r 2 + 8#64, 8)]
          (4 * G.fee + V.total (slots tx).length) fun q _ =>
            Verdict tx.CheckTransaction (q 10)) := by
  obtain ⟨G, V, S, r, m, rt, lib, sets, gl, jumps, sizes, code, ready, slot, shown, own, at_⟩ :=
    exists_tx tx small (depth := 584) (calls := 4) (by decide) (by decide)
  exact ⟨G, V, r, m, leads_txSanity rt gl lib sets jumps sizes code ready slot shown own at_ size⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
