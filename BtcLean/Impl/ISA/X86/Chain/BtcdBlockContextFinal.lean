import BtcLean.Impl.ISA.RV64.Chain.TimeArray
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockContextErrors
import BtcLean.Impl.ISA.X86.Chain.BtcdIsFinalized
import BtcLean.Impl.ISA.X86.Chain.FinalState
import BtcLean.Impl.ISA.X86.Chain.Go.BoxTactic

/-!
  # The lock times in btcd's checkBlockContext on x86-64

  Checked claims:
  * `leads_contextFinal`: the function rejects a block with a transaction that is not final,
    and otherwise goes on at the height of the coinbase.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Pointers BoxAt count_le)
open BtcLean.Impl.ISA.RV64.Chain (shift_three)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : SanityCall} {a : Word} {e height time : Nat} {f : Flags}
  {fs : Word}

/-- A small number in the low half of a register. -/
theorem half_same {n : Nat} (small : n < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The function looks at one transaction. -/
private theorem leads_finalStep {post : State → Prop} (libs : BlockContextLibs G S)
    (room : BlockContextRoom G c) (items : Pointers G.base S (BoxAt G.base S) a c.txs)
    (at_bs : ∀ i < c.txs.length, c.bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : c.txs.length < 2 ^ 63) (low : height < 2 ^ 31) (soon : time < 2 ^ 62) {i : Nat}
    (lt : i < c.txs.length) (small : c.txs[i].strippedSize < 2 ^ 31)
    (paid : idCost G c.txs[i] + 2 * G.fee ≤ e) {more : List (Word × Nat)} {r : Nat → Word}
    {g : Flags} {m : Memory} (st : FinalState G S c more e a height time i r m)
    (bad : ¬FinalAt c.txs[i] height time → ∀ q g heap, ContextError G c f 0x7c42d1#64 q g heap fs →
      Leads G.p G.lib ⟨0x7c42d1#64, q, g, heap, fs⟩ post)
    (next : FinalAt c.txs[i] height time → ∀ q g heap,
      FinalState G S c more e a height time (i + 1) q heap →
      Leads G.p G.lib ⟨0x7c42a0#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c42a0#64, r, g, m, fs⟩ post := by
  obtain ⟨st, list, len, level, wall, seconds, at0, at1, at2, at3⟩ := st
  context_open room st
  have one : c.txs[i]? = some c.txs[i] := List.getElem?_eq_getElem lt
  obtain ⟨shown, inside, box⟩ := items.at_ lt
  replace shown : Shown (reads G.p) 8 _ := shown
  have at_b := at_bs i lt
  rw [← shift_three] at shown inside box at_b
  xgo_run
  rw [ite_eq_right ((count_le (by omega) (by omega)).not.mpr (by omega))]
  xgo_run
  xgo_boxes leads_isFinalized (tx := c.txs[i]) (height := height) (time := time) code
    with q heap ⟨flag, value, final⟩
  · exact half_same low
  xgo_run
  cases flag with
  | false =>
    rw [ite_eq_left (by rw [value]; rfl)]
    refine bad (final.not.mp (by decide)) _ _ _ (contextError_final (more := more)
      (e := e - (idCost G c.txs[i] + 2 * G.fee)) libs room (st := ?_) at_b one box small
      (by xtx_fact))
    rw [Nat.add_sub_of_le paid]
    context_state
  | true =>
    rw [ite_eq_right (by rw [value]; decide)]
    xgo_run 320
    refine next (final.mp rfl) _ _ _ ⟨by context_state, by xtx_fact, by xtx_fact, by xtx_fact,
      by xtx_fact, by xtx_fact, by xtx_fact, ?_, ?_, by xtx_fact⟩
    · simp only [↓readPut, half_same low]
    · simp only [↓readPut, BitVec.ofNat_add]

/-- The first `i` transactions are final. The function goes on at `0x7c4358` if the others
are final, too. -/
theorem leads_contextFinal {post : State → Prop} (libs : BlockContextLibs G S)
    (room : BlockContextRoom G c) (items : Pointers G.base S (BoxAt G.base S) a c.txs)
    (at_bs : ∀ i < c.txs.length, c.bs[i]? = some (S.data (a + BitVec.ofNat 64 (8 * i))))
    (few : c.txs.length < 2 ^ 63) (short : ∀ tx ∈ c.txs, tx.strippedSize < 2 ^ 31)
    (pay : ∀ tx ∈ c.txs, idCost G tx + 2 * G.fee ≤ e) (low : height < 2 ^ 31)
    (soon : time < 2 ^ 62) {i : Nat} (le : i ≤ c.txs.length) {more : List (Word × Nat)}
    {r : Nat → Word} {g : Flags} {m : Memory}
    (st : FinalState G S c more e a height time i r m)
    (before : ∀ tx ∈ c.txs.take i, FinalAt tx height time)
    (bad : (¬∀ tx ∈ c.txs, FinalAt tx height time) → ∀ q g heap,
      ContextError G c f 0x7c42d1#64 q g heap fs →
      Leads G.p G.lib ⟨0x7c42d1#64, q, g, heap, fs⟩ post)
    (good : (∀ tx ∈ c.txs, FinalAt tx height time) → ∀ q g heap,
      BlockContextState G S c more e q heap →
      readLE heap (c.u 4 + 18446744073709551464#64) 4 = BitVec.ofNat 64 height →
      q 1 = BitVec.ofNat 64 height → Leads G.p G.lib ⟨0x7c4358#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7c42a0#64, r, g, m, fs⟩ post := by
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · obtain ⟨st, list, len, level, wall, seconds, at0, at1, at2, at3⟩ := st
    context_open room st
    xgo_run
    rw [ite_eq_left le_rfl]
    rw [List.take_length] at before
    exact good before _ _ m (by context_state) level (by xtx_fact)
  refine leads_finalStep libs room items at_bs few low soon lt (short _ (List.getElem_mem lt))
    (pay _ (List.getElem_mem lt)) st (fun no => bad fun all => no (all _ (List.getElem_mem lt)))
    fun yes q g heap st => leads_contextFinal libs room items at_bs few short pay low soon
      (i := i + 1) lt st ?_ bad good
  rw [List.take_add_one, List.getElem?_eq_getElem lt]
  intro tx mem
  rcases List.mem_append.mp mem with mem | mem
  · exact before tx mem
  · rw [List.mem_singleton.mp mem]
    exact yes
termination_by c.txs.length - i

end BtcLean.Impl.ISA.X86.Chain
