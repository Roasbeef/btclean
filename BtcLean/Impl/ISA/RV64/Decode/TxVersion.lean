import BtcLean.Impl.ISA.RV64.Decode.CopyStart
import BtcLean.Impl.ISA.RV64.Decode.OpenWindows
import BtcLean.Impl.ISA.RV64.Decode.Outputs

/-!
  # The version and the first count of a transaction

  Checked claims:

  * `leads_txVersion`: the function reads the version and a variable-length integer.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc : Word} {cost rate spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function reads the version and a variable-length integer. -/
theorem leads_txVersion (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k W m s bs)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (u11 : u 11 = bufferReaderTable) (u12 : u 12 = r 12) (u15 : u 15 = r 15)
    (u17 : u 17 = 8#64)
    (fail : (∀ v t, Codec.decode (α := UInt32) bs = some (v, t) → CompactSize.decode t = none) →
      ∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ (v : UInt32) t n rest heap k' u, Codec.decode bs = some (v, t) →
      CompactSize.decode t = some (n, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate (spare + 16 * G.fee) k' W heap s rest →
      readLE heap (r 10) 4 = BitVec.ofNat 64 v.toNat → u 2 = r 2 + 18446744073709551136#64 →
      u 27 = G.thread → u 10 = n.toBitVec →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 256#64, u, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 162#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, small, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txVersion.loaded (code .txDecode)
  have near₂ := txShort.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  go_rest 480
  have hold := own.pool
  go_run
  go_keep hold leads_readAtLeast (n := 4) (bs := bs) (cap := 8) rt site.lib.gl tables
    with q heap got
  replace own := own.keep hold bytes (by region)
  by_cases enough : 4 ≤ bs.length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    refine fail (fun v t yes => ?_) _ _ s W (by simpa only [readPut] using got)
      (site.made own now)
    rw [Parse.word32_none (by omega)] at yes
    cases yes
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer', text⟩ := got
  obtain ⟨version, decoded, value⟩ := Parse.word32_some enough
  replace value : readLE heap (r 15) 4 = BitVec.ofNat 64 version.toNat :=
    (value _ _ text).trans (field_word _)
  have rest : (bs.drop 4).length + 4 = bs.length := by rw [List.length_drop]; omega
  go_run 66
  rw [BitVec.or_comm (readLE heap (r 15) 1), four_join, value]
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  replace buffer' := buffer'.same (heap := storeLE 4 heap (r 10) (BitVec.ofNat 64 version.toNat))
    (by region)
  have paid := Nat.mul_le_mul_right G.fee (show (bs.drop 4).length + 4 ≤ bs.length by omega)
  rw [Nat.add_mul] at paid
  have paid' := Nat.mul_le_mul_left rate (show (bs.drop 4).length ≤ bs.length by omega)
  generalize bs.drop 4 = tail at *
  go_keep hold leads_readVarInt (bs := tail) rt site.lib.gl site.lib.tables with q₂ heap₂ got
  replace own := own.keep hold bytes (by region)
  unfold VarIntOut at got
  rcases found : CompactSize.decode tail with _ | ⟨n, left⟩
  · rw [found] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    refine fail (fun v t yes => ?_) _ _ s W (by simpa only [readPut] using got)
      (site.made own now)
    rw [decoded] at yes
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj yes)
    exact found
  rw [found] at got
  obtain ⟨yes, buffer'', count⟩ := got
  have less := count_takes found
  have paid₂ := Nat.mul_le_mul_right G.fee less
  rw [Nat.succ_mul] at paid₂
  have paid₃ := Nat.mul_le_mul_left rate less.le
  go_run 94
  refine next version tail n left _ _ _ decoded found ⟨now, own, whole.same code jumps (by region)
    (by region) (by region), buffer'', by omega, ?_⟩ ?_ ?_ ?_ ?_
  · omega
  all_goals rv_fact
  exact stored_word _

end BtcLean.Impl.ISA.RV64.Decode
