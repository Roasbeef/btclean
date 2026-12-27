import BtcLean.Impl.ISA.RV64.Decode.CopyAt
import BtcLean.Impl.ISA.RV64.Decode.CopyWindows
import BtcLean.Impl.ISA.RV64.Decode.CountBytes
import BtcLean.Impl.ISA.RV64.Decode.OwnNew
import BtcLean.Impl.ISA.RV64.Decode.PoolMove
import BtcLean.Impl.ISA.RV64.Decode.ReadAtLeast
import BtcLean.Impl.ISA.RV64.Decode.TxSite
import BtcLean.Impl.ISA.RV64.Decode.OwnRecord
import BtcLean.Impl.ISA.RV64.Parse.WordRead

/-!
  # The lock time and the memory for all scripts

  Checked claims:

  * `leads_copyStart`: the function reads the lock time and makes one array for all scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc : Word} {cost spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

set_option maxRecDepth 65536 in
/-- The function reads the lock time and makes one array for all scripts. -/
theorem leads_copyStart (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k W m s bs)
    (reserve : 8 * G.fee ≤ spare) (u2 : u 2 = r 2 + 18446744073709551136#64)
    (u27 : u 27 = G.thread) (u11 : u 11 = BitVec.ofNat 64 s.used)
    (fail : Codec.decode (α := UInt32) bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ (lock : UInt32) rest Z heap k' v, Codec.decode bs = some (lock, rest) →
      CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k' ((Z, s.used) :: W) heap s rest →
      climb G s.size + 8 * (rest.length * G.fee) + 64 * rest.length + spare ≤ k' + G.fee →
      Owned G.p.readable G.p.writable 1 (Z, s.used) → Same (r 10, 56) m heap →
      (∀ q ∈ s.kept ++ W, Same q m heap) →
      readLE heap (r 10 + 56#64) 4 = BitVec.ofNat 64 lock.toNat →
      readLE heap (r 2 + 18446744073709551552#64) 8 = Z →
      readLE heap (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 s.used →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 → v 6 = 0#64 →
      v 7 = 0#64 → v 10 = Z → v 12 = BitVec.ofNat 64 s.used →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2354#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2238#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txLockTime.loaded (code .txDecode)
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
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  have saved := same_next (K := s.kept) (W := W) (fun _ _ _ _ => rfl) same fun _ => id
  go_keep hold leads_readAtLeast (n := 4) (bs := bs) (cap := 8) rt site.lib.gl tables
    with q heap got
  · exact table
  · exact buffer.same (by region)
  replace own := own.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => id
  by_cases enough : 4 ≤ bs.length
  swap
  · rw [FullRead, ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    exact fail (Parse.word32_none (by omega)) _ _ s W (by simpa only [readPut] using got)
      (site.made own now)
  rw [FullRead, ite_eq_left enough] at got
  obtain ⟨good, buffer', text⟩ := got
  obtain ⟨lock, decoded, value⟩ := Parse.word32_some enough
  replace value : readLE heap (r 15) 4 = BitVec.ofNat 64 lock.toNat :=
    (value _ _ text).trans (field_word _)
  have rest : (bs.drop 4).length + 4 = bs.length := by rw [List.length_drop]; omega
  have type : Within S.I (0x4a1a40#64, 48) := tables.byte.own
  have size₁ : readLE S.start 0x4a1a40#64 8 = 1#64 := tables.byte.read 0 8 1 (by decide)
  go_run 66
  rw [BitVec.or_comm (readLE heap (r 15) 1), four_join, value]
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace own := own.keep hold same₁ (by region)
  replace saved := same_next saved same₁ fun _ => id
  have live := hold.live
  have paid := Nat.mul_le_mul_right G.fee (show (bs.drop 4).length + 4 ≤ bs.length by omega)
  rw [Nat.add_mul] at paid
  generalize bs.drop 4 = tail at *
  go_keep hold rt.makeSlice _ _ _ 1 s.used s.used 1 with q₂ heap₂ ⟨new₁, held₁, zero₁⟩
  simp only [Nat.one_mul] at now new₁ held₁ zero₁ bytes
  replace own := (own.keep (hold.less (by region)) bytes (by region)).cons now (by region)
    (by region) new₁ (by region) live
  replace saved := same_next saved bytes fun _ => id
  replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
    (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
    (by region) le_rfl le_rfl
  unfold txFrame txRanges at now
  replace hold := own.pool
  go_run 116
  refine leads_hold hold now (by region) (by region) fun hold now same₂ => ?_
  replace own := own.keep hold same₂ (by region)
  replace saved := same_next saved same₂ fun _ => .tail _
  have before : Same (r 12, 40) heap (storeLE 8 heap₂ (r 2 + 18446744073709551552#64) (q₂ 10)) := by
    region
  refine next lock _ (q₂ 10) _ _ _ decoded ⟨now, ?_, whole.same code jumps
    (by region) (by region) (by region), buffer'.same before⟩ (by omega) ?_ (by region)
    saved ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact own
  all_goals rv_fact
  exact stored_word _

end BtcLean.Impl.ISA.RV64.Decode
