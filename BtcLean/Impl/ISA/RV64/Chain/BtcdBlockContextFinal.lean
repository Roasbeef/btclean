import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.RV64.Chain.BtcdIsFinalized

/-!
  # The lock times in btcd's checkBlockContext on RV64

  Checked claims:
  * `leads_contextFinal`: the function rejects a block with a transaction that is not final,
    and otherwise goes on at the height of the coinbase.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {D : DeploymentView} {old : List (Word × Nat)}
  {c : SanityCall} {a : Word} {e height time : Nat}

set_option maxRecDepth 65536 in
/-- The first `i` transactions are final. The function goes on at `0x2f5bca` if the others
are final, too. -/
theorem leads_contextFinal {post : Btcd.RiscV.State → Prop} (libs : BlockContextLibs G S)
    (room : BlockContextRoom G c) (items : Pointers G S (BoxAt G S) a c.txs)
    (at_bs : ∀ i < c.txs.length, c.bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : c.txs.length < 2 ^ 63) (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31)
    (pay : ∀ tx ∈ c.txs, idCost G tx + 2 * G.fee ≤ e) (low : height < 2 ^ 31)
    (soon : time < 2 ^ 62) {i : Nat} (le : i ≤ c.txs.length) {more : List (Word × Nat)}
    {r : Nat → Word} {m : Memory} (st : BlockContextState G S D old c more e r m)
    (len : readLE m (c.sp + 96#64) 8 = BitVec.ofNat 64 c.txs.length)
    (level : readLE m (c.sp + 64#64) 4 = BitVec.ofNat 64 height)
    (wall : readLE m (c.sp + 72#64) 8 = 0#64)
    (seconds : readLE m (c.sp + 80#64) 8 = BitVec.ofNat 64 (time + epoch))
    (at5 : r 5 = BitVec.ofNat 64 height) (at6 : r 6 = BitVec.ofNat 64 i)
    (at10 : r 10 = a + BitVec.ofNat 64 (8 * i)) (at11 : r 11 = BitVec.ofNat 64 c.txs.length)
    (before : ∀ tx ∈ c.txs.take i, FinalAt tx height time)
    (bad : (¬∀ tx ∈ c.txs, FinalAt tx height time) → ∀ q heap,
      ContextError G D old c 0x2f5b7a#64 q heap → Leads G.p G.lib ⟨0x2f5b7a#64, q, heap⟩ post)
    (good : (∀ tx ∈ c.txs, FinalAt tx height time) → ∀ q heap,
      BlockContextState G S D old c more e q heap →
      readLE heap (c.sp + 64#64) 4 = BitVec.ofNat 64 height → q 5 = BitVec.ofNat 64 height →
      Leads G.p G.lib ⟨0x2f5bca#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2f5b5a#64, r, m⟩ post := by
  have st' := st
  obtain ⟨now, stock, ⟨jumps, work, header, context, points, time_, code, witness, merkle, sizes⟩,
    top, thread, back, chain, self, node, msg⟩ := st
  have frame := room.frame
  have still := now.world.still
  have skirts := now.skirts
  go_run
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [ite_eq_left le_rfl]
    rw [List.take_length] at before
    exact good before _ m (by context_state) level (by tx_fact)
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  have one : c.txs[i]? = some c.txs[i] := List.getElem?_eq_getElem lt
  obtain ⟨shown, inside, box⟩ := items.at_ lt
  have at_b := at_bs i lt
  have small := short _ (List.getElem_mem lt)
  have paid := pay _ (List.getElem_mem lt)
  generalize at_p : a + BitVec.ofNat 64 (8 * i) = p at *
  go_run
  go_stock leads_isFinalized (tx := c.txs[i]) (height := height) (time := time) code
    with q heap ⟨flag, value, final⟩
  go_run
  cases flag with
  | false =>
    rw [ite_eq_left (by decide)]
    refine bad (fun all => ?_) _ _ (contextError_final (more := more)
      (e := e - (idCost G c.txs[i] + 2 * G.fee)) libs room (st := ?_) at_b one box small
      (by tx_fact))
    · exact absurd (final.mpr (all _ (List.getElem_mem lt))) (by decide)
    · rw [Nat.add_sub_of_le paid]
      context_state
  | true =>
    rw [ite_eq_right (by decide)]
    go_run 234
    refine leads_contextFinal libs room items at_bs few short pay low soon (i := i + 1) lt
      (more := more) (by context_state) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
      ?_ ?_ ?_ (by tx_fact) ?_ bad good
    · simp only [↓readPut, height_signed low]
    · simp only [↓readPut, BitVec.ofNat_add]
    · simp only [↓readPut, ← at_p, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add, Nat.mul_one]
    · rw [List.take_add_one, one]
      intro tx mem
      rcases List.mem_append.mp mem with mem | mem
      · exact before tx mem
      · rw [List.mem_singleton.mp mem]
        exact final.mp rfl
termination_by c.txs.length - i

end BtcLean.Impl.ISA.RV64.Chain
