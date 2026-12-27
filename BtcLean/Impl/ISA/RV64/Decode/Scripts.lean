import BtcLean.Impl.ISA.RV64.Decode.CopyStart
import BtcLean.Impl.ISA.RV64.Decode.LoopInputs
import BtcLean.Impl.ISA.RV64.Decode.LoopOutputs
import BtcLean.Impl.ISA.RV64.Decode.TxDone

/-!
  # The end of btcd's transaction reader

  Behind the witnesses the function reads the lock time, copies all scripts into one array
  and returns.

  Checked claims:

  * `leads_scripts`: the function returns with the transaction in memory, or with an error if
    there is no lock time.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BlockRules
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc A P B O : Word} {cost k spare : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {ins : List TxIn} {wits : List WitnessStack} {outs : List TxOut} {ps qs D : Nat → Word}
  {Q : Nat → Nat → Word}

/-- A part of an unchanged range. -/
theorem same_part {a : Word} {N o n : Nat} {M : Memory} (h : Same (a, N) m M)
    (fit : o + n ≤ N) : Same (a + BitVec.ofNat 64 o, n) m M := fun x hit =>
  h x (RV64.Chain.part_slice fit x hit)

/-- Stores to other places keep the transaction. -/
theorem TxRead.later {M : Memory} (h : TxRead G r A P B O ins wits outs ps qs D Q m s)
    (apart : ArraysApart A P B O D wits ins.length outs.length)
    (rows : ∀ q ∈ txRows A P B O D ins wits outs W, Same q m M) (kept : ∀ q ∈ s.kept, Same q m M)
    (msg : Same (r 10, 56) m M) : TxRead G r A P B O ins wits outs ps qs D Q M s where
  count := h.count
  inputs := h.inputs.outside mem_inputRows mem_inputPtrs apart.ap (fun q mem x hit _ =>
    rows q mem x hit) kept (fun q mem x hit => ⟨q, mem, hit⟩) (same_part (o := 8) msg (by decide))
  outputs := h.outputs.same (rows _ mem_outputRows) (rows _ mem_outputPtrs) kept
    (fun q mem x hit => ⟨q, mem, hit⟩) (same_part (o := 32) msg (by decide))
  witnesses := h.witnesses.same (fun j lt => by
      have := h.count
      rw [stackCell_eq]
      exact same_inside (part_inside mem_inputRows (by omega)) rows)
    (fun q mem => rows q (List.mem_append_left _ mem)) kept fun q mem x hit => ⟨q, mem, hit⟩

/-- Behind the witnesses, the function reads the lock time, copies the scripts and returns. -/
theorem leads_scripts (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k (txRows A P B O D ins wits outs W) m s bs)
    (read : TxRead G r A P B O ins wits outs ps qs D Q m s)
    (few : ∀ w ∈ wits, w.val.length < 2 ^ 32)
    (total : cellBytes (txCells A B D ins wits outs) = s.used) (small : s.used < 2 ^ 32)
    (reserve : 8 * G.fee ≤ spare) (u2 : u 2 = r 2 + 18446744073709551136#64)
    (u27 : u 27 = G.thread) (u11 : u 11 = BitVec.ofNat 64 s.used)
    (fail : Codec.decode (α := UInt32) bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ (lock : UInt32) rest (q : Nat → Word) heap N, Codec.decode bs = some (lock, rest) →
      q 10 = 0#64 →
      (∀ tx : Tx, (slots tx).map (·.input) = ins → (slots tx).map (·.witness) = wits →
        tx.body.outputs.val = outs →
        readLE m (r 10) 4 = BitVec.ofNat 64 tx.body.version.toNat → tx.body.lockTime = lock →
        TxDone G S m₀ heap (r 10) (r 12) (r 8) old N cost spare tx rest s) → out q heap) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2238#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  refine leads_copyStart site st reserve u2 u27 u11 fail ?_
  intro lock rest Z M k' v found state budget array msg saved lock' slot₁ slot₂ v2 v27 v5 v6 v7
    v10 v12
  have pairs := (List.pairwise_cons.mp state.pairs).2
  have apart : ArraysApart A P B O D wits ins.length outs.length := .of pairs
  have read' : TxRead G r A P B O ins wits outs ps qs D Q M s :=
    read.later apart (fun q mem => saved q (List.mem_append_right _ mem))
      (fun q mem => saved q (List.mem_append_left _ mem)) msg
  have plan := read'.plan pairs few total small array
  have loop : CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k' Z s.used
      (txRows A P B O D ins wits outs W) M [] (txCells A B D ins wits outs) M s rest :=
    ⟨plan, state, .start, fun _ _ => rfl, ⟨slot₁, slot₂⟩⟩
  have size₁ := read'.inputs.few
  have size₂ := read'.outputs.few
  refine leads_copyInputs (cells := txCells A B D ins wits outs) site read'.inputs.len
    read'.inputs.ptr (by omega) (fun j lt => read'.input_link apart few lt) ?_ loop rfl
    (Nat.zero_add _) v2 v27 v5 v6 v7 v10 v12
  intro done heap v loop all v2 v27 v5 v6 v7 v10 v12
  refine leads_copyOutputs (cells := txCells A B D ins wits outs) site read'.outputs.len
    read'.outputs.ptr (by omega) (fun j lt => read'.output_link apart lt) ?_ loop all
    (Nat.zero_add _) v2 v27 v5 v6 v7 v10 v12
  intro heap q loop q10 made
  refine next lock rest q heap ((Z, s.used) :: txRows A P B O D ins wits outs W) found q10
    fun tx inputs items outputs version lockTime => ?_
  have behind : Behind G (S.keep heap ((r 10, 64) :: (Z, s.used) ::
      txRows A P B O D ins wits outs W)) r A P B O Z s.used D ins wits outs W M heap := by
    refine ⟨?_, loop.msg, ?_, small, array.toShown, rfl, fun q mem => keep_within mem, apart⟩
    · have other := loop.copied.other
      rwa [List.append_nil] at other
    · intro c mem
      have fits := loop.copied.moved c mem
      rwa [total] at fits
  refine ⟨read'.made behind few site.args.tx.toShown inputs items outputs ?_ ?_, made,
    loop.state.buffer, ?_⟩
  · exact (msg.read (by region)).trans version
  · rw [lockTime]
    exact lock'
  · have := loop.state.now.room
    dsimp only at this
    omega

end BtcLean.Impl.ISA.RV64.Decode
