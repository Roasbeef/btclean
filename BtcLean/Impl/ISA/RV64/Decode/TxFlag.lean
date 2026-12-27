import BtcLean.Impl.ISA.RV64.Decode.CopyStart
import BtcLean.Impl.ISA.RV64.Decode.OpenWindows
import BtcLean.Impl.ISA.RV64.Decode.Outputs

/-!
  # The witness flag of a transaction

  Checked claims:

  * `txError_flag`: a flag that is neither 0 nor 1 is an error.
  * `leads_txFlag`: the function makes room for the flag. If the first count is zero, it reads
    the flag and the number of inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc : Word} {cost rate spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

/-- One byte is less than 256. -/
theorem one_lt (m : Memory) (a : Word) : (readLE m a 1).toNat < 256 := by
  rw [readLE_toNat _ _ (by decide)]
  exact number_lt m a 1

set_option maxRecDepth 65536 in
/-- A flag that is neither 0 nor 1 is an error. -/
theorem txError_flag (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k [(f, 1)] m s bs)
    (reserve : 8 * G.fee ≤ spare) (shown : Shown G.p.readable 1 (f, 1))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = f)
    (fail : ∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 322#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, -, -, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txErrorFlag.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  go_rest 480
  have type : Within S.I (0x509aa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x509aa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have small : Within S.I (0x5e53e0#64, 2048) := tables.small.constant.own
  have small' : Shown G.p.readable 8 (0x5e53e0#64, 2048) := tables.small.shown
  have barrier := rt.flag
  go_hold small
  have hold := own.pool.input small
  go_run 4
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  obtain ⟨b, value⟩ : ∃ b, b = readLE (storeLE 8 (storeLE 8 m (r 2 + 18446744073709551592#64) 0#64)
    (r 2 + 18446744073709551600#64) 0#64) f 1 := ⟨_, rfl⟩
  have low : b.toNat < 256 := by
    rw [value]
    exact one_lt _ _
  go_run 8
  rw [← value]
  go_run 30
  obtain ⟨c, eq, few⟩ : ∃ c, b <<< 3 = BitVec.ofNat 64 c ∧ c < 2041 :=
    ⟨8 * b.toNat, by bv_omega, by omega⟩
  rw [eq, BitVec.add_comm _ 0x5e53e0#64]
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  have live := hold.live
  go_keep hold site.lib.lib.sprintfFlag _ _ _ (0x5e53e0#64 + BitVec.ofNat 64 c) with q heap₂ ⟨short, text, _⟩
  · rv_fact
  · rw [Symbolic.read_eight]
  · exact RV64.Chain.shown_slice (k := 1) small' (by omega)
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.cons text live
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  replace live := hold.live
  go_keep hold rt.newObject _ _ _ 32 8 with v heap₃ ⟨new, obj, _⟩
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.cons new live
  go_run
  go_meet_keep hold 0x2ac03a [10 ↦ v 10] with w heap₄
  replace own := own.keep (hold.less (by region)) bytes (by region)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  go_return
  exact fail _ _ s _ (by simp only [readPut]; decide) (site.made own now)

end BtcLean.Impl.ISA.RV64.Decode
