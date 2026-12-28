import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.RV64.Decode.RecordTakes
import BtcLean.Impl.ISA.RV64.Parse.WordRead
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadAtLeast
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadVarInt
import BtcLean.Impl.ISA.X86.BtcdDecode.TxLink
import BtcLean.Impl.ISA.X86.BtcdDecode.TxMadeSite
import BtcLean.Impl.ISA.X86.BtcdDecode.TxState
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet

/-!
  # The version of a transaction in btcd on x86-64

  The function reads the version and the number of inputs.

  Checked claims: `leads_txVersion` runs the function up to the flag of the
  witnesses.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaMade ArenaOwn BufferAt climb)
open BtcLean.Impl.ISA.X86.Go Wide
open BtcLean.Serialize

variable {G : Program} {S : Given} {pool r u : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {cost rate spare k : Nat} {s : Arena} {bs : List UInt8}
  {fl pc fs : Word} {f g : Flags} {out : (Nat → Word) → Memory → Prop}

set_option maxRecDepth 65536 in
/-- The function reads the version and a variable-length integer. -/
theorem leads_txVersion (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 4, ws, cost, m₀⟩ fl rate spare k W m s bs)
    (mid : Midway G 488 r m₀ u m) (u3 : u 3 = bufferReaderTable) (u1 : u 1 = r 1)
    (u8 : u 8 = r 8) (u10 : u 10 = 8#64)
    (fail : (∀ v t, Codec.decode (α := UInt32) bs = some (v, t) → CompactSize.decode t = none) →
      ∀ q heap t N, q 0 ≠ 0#64 → ArenaMade G.base m₀ heap (r 11) old N t → out q heap)
    (next : ∀ (v : UInt32) t n rest heap k' u g, Codec.decode bs = some (v, t) →
      CompactSize.decode t = some (n, rest) →
      TxState G S r ⟨r 4, ws, cost, m₀⟩ fl rate (spare + 16 * G.fee) k' W heap s rest →
      readLE heap (r 0) 4 = BitVec.ofNat 64 v.toNat → Midway G 488 r m₀ u heap →
      u 0 = n.toBitVec →
      Leads G.p G.lib ⟨btcdAMD64TxDecodeBase + 315#64, u, g, heap, fs⟩
        (Returned G ⟨pc, r, f, m₀, fs⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdAMD64TxDecodeBase + 197#64, u, g, m, fs⟩
      (Returned G ⟨pc, r, f, m₀, fs⟩ ws cost out) := by
  obtain ⟨now, own, frame, returns, buffer, small, budget⟩ := st
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  have under : (r 4 + 18446744073709551120#64).toNat ≤ (r 4).toNat := by
    have := ready.stack.low
    have := (r 4).isLt
    bv_omega
  have hold := site.linked now own.pool under
  obtain ⟨linked, held⟩ := hold
  xgo_resume 488
  xgo_run
  xgo_keep held leads_readAtLeast (n := 4) (bs := bs) (cap := 8) rt site.lib.gl site.lib.tables
    code with q heap got
  · exact buffer.same (by region)
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ mem, Part.refl⟩) bytes (by region)
  by_cases enough : 4 ≤ bs.length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    xgo_run
    rw [ite_eq_right got]
    xgo_run
    xgo_return
    refine fail (fun v t yes => ?_) _ _ s W (by simpa only [readPut] using got)
      (site.made own now)
    rw [RV64.Parse.word32_none (by omega)] at yes
    cases yes
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer', text⟩ := got
  obtain ⟨version, decoded, value⟩ := RV64.Parse.word32_some enough
  replace value : readLE heap (r 8) 4 = BitVec.ofNat 64 version.toNat :=
    (value _ _ text).trans (RV64.Decode.field_word _)
  xgo_run
  have rest : (bs.drop 4).length + 4 = bs.length := by rw [List.length_drop]; omega
  have paid := Nat.mul_le_mul_right G.fee (show (bs.drop 4).length + 4 ≤ bs.length by omega)
  rw [Nat.add_mul] at paid
  have paid' := Nat.mul_le_mul_left rate (show (bs.drop 4).length ≤ bs.length by omega)
  xgo_keep held leads_readVarInt (bs := bs.drop 4) rt site.lib.gl site.lib.tables code
    with q₂ heap₂ got₂
  · exact buffer'.same (by region)
  replace own := own.keep (held.less fun t mem => ⟨t, .tail _ mem, Part.refl⟩) bytes (by region)
  unfold VarIntOut at got₂
  rcases found : CompactSize.decode (bs.drop 4) with _ | ⟨n, left⟩
  · rw [found] at got₂
    xgo_run
    rw [ite_eq_right got₂]
    xgo_run
    xgo_return
    refine fail (fun v t yes => ?_) _ _ s W (by simpa only [readPut] using got₂)
      (site.made own now)
    rw [decoded] at yes
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj yes)
    exact found
  rw [found] at got₂
  obtain ⟨yes, buffer'', count⟩ := got₂
  have less := RV64.Decode.count_takes found
  have paid₂ := Nat.mul_le_mul_right G.fee less
  rw [Nat.succ_mul] at paid₂
  have paid₃ := Nat.mul_le_mul_left rate less.le
  xgo_run 315
  replace now := now.less (fun t mem => ⟨t, mem, Part.refl⟩)
    (fun t mem => ⟨t, .tail _ mem, Part.refl⟩) (by region : Covered [] []) le_rfl le_rfl
  refine next version (bs.drop 4) n left _ _ _ _ decoded found ⟨now, own, ?_, returns, buffer'',
    by omega, ?_⟩ ?_ ?_ count
  · exact whole.same code (by region) (by region)
  · omega
  · x_fact
    have := version.toNat_lt
    apply BitVec.eq_of_toNat_eq
    simp
  · xgo_midway

end BtcLean.Impl.ISA.X86.BtcdDecode
