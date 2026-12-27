import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.OwnRecord
import BtcLean.Impl.ISA.RV64.Decode.PoolMove
import BtcLean.Impl.ISA.RV64.Decode.TxWindows

/-!
  # The errors of btcd's transaction reader about counts

  The function refuses a transaction with too many inputs, outputs or witness items.

  Checked claims:

  * `txError_inputs`, `txError_outputs`, `txError_items`: each copy of the code returns
    an error, and the caller gets the script buffer back.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ : Memory}
  {ws old : List (Word × Nat)} {f pc : Word} {cost rate spare : Nat}
  {out : (Nat → Word) → Memory → Prop}

/-- The code at `at_` returns an error from the transaction reader. -/
def TxError (G : Program) (S : Given) (r : Nat → Word) (ws old : List (Word × Nat))
    (cost rate spare : Nat) (m₀ : Memory) (f at_ pc : Word)
    (out : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ (k : Nat) (m : Memory) (s : Arena) (bs : List UInt8) (u : Nat → Word)
    (W : List (Word × Nat)), TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k W m s bs →
    u 2 = r 2 + 18446744073709551136#64 → u 27 = G.thread →
    (∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap) →
    Leads G.p G.lib ⟨at_, u, m⟩ (Returned G ⟨pc, r, m₀⟩ ws cost out)

set_option maxRecDepth 65536 in
/-- There are too many inputs. -/
theorem txError_inputs (site : TxSite G S pool r start ws old) (reserve : 8 * G.fee ≤ spare) :
    TxError G S r ws old cost rate spare m₀ f (btcdRV64TxDecodeBase + 544#64) pc out := by
  intro k m s bs u W st u2 u27 fail
  obtain ⟨now, own, frame, -, -, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txErrorInputs.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  go_rest 480
  have type : Within S.I (0x509aa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x509aa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have limits : Within S.I (0x5d0d18#64, 344) := tables.limits.constant.own
  have limits' : Shown G.p.readable 8 (0x5d0d18#64, 344) := tables.limits.shown
  have barrier := rt.flag
  go_hold limits
  have hold := own.pool.input limits
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  have live := hold.live
  go_keep hold rt.convT64 with v₁ heap₁ ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.unseen unseen₁ live
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  replace live := hold.live
  go_keep hold rt.sprintf _ _ _ [(v₁ 10, 8), (0x5d0d18#64, 344)] 2 with q heap₂ ⟨short, text, _⟩
  · simp only [Nat.reduceMul]
    region
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero] <;>
      exact .number _ 8 (by decide) (by region) (by region)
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
  go_meet_keep hold 0x2ac134 [10 ↦ v 10] with w heap₄
  replace own := own.keep (hold.less (by region)) bytes (by region)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  go_return
  exact fail _ _ s W (by simp only [readPut]; decide) (site.made own now)

set_option maxRecDepth 65536 in
/-- There are too many outputs. -/
theorem txError_outputs (site : TxSite G S pool r start ws old) (reserve : 8 * G.fee ≤ spare) :
    TxError G S r ws old cost rate spare m₀ f (btcdRV64TxDecodeBase + 1402#64) pc out := by
  intro k m s bs u W st u2 u27 fail
  obtain ⟨now, own, frame, -, -, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txErrorOutputs.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  go_rest 480
  have type : Within S.I (0x509aa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x509aa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have limits : Within S.I (0x5d0d18#64, 344) := tables.limits.constant.own
  have limits' : Shown G.p.readable 8 (0x5d0d18#64, 344) := tables.limits.shown
  have barrier := rt.flag
  go_hold limits
  have hold := own.pool.input limits
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  have live := hold.live
  go_keep hold rt.convT64 with v₁ heap₁ ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.unseen unseen₁ live
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  replace live := hold.live
  go_keep hold rt.sprintf _ _ _ [(v₁ 10, 8), (0x5d0d18#64, 344)] 2 with q heap₂ ⟨short, text, _⟩
  · simp only [Nat.reduceMul]
    region
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero] <;>
      exact .number _ 8 (by decide) (by region) (by region)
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
  go_meet_keep hold 0x2ac48c [10 ↦ v 10] with w heap₄
  replace own := own.keep (hold.less (by region)) bytes (by region)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  go_return
  exact fail _ _ s W (by simp only [readPut]; decide) (site.made own now)

set_option maxRecDepth 65536 in
/-- There are too many witness items. -/
theorem txError_items (site : TxSite G S pool r start ws old) (reserve : 8 * G.fee ≤ spare) :
    TxError G S r ws old cost rate spare m₀ f (btcdRV64TxDecodeBase + 3552#64) pc out := by
  intro k m s bs u W st u2 u27 fail
  obtain ⟨now, own, frame, -, -, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txErrorItems.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  go_rest 480
  have type : Within S.I (0x509aa0#64, 48) := tables.messageError.own
  have size : readLE S.start 0x509aa0#64 8 = 32#64 :=
    tables.messageError.read 0 8 32 (by decide)
  have limits : Within S.I (0x5d0d18#64, 344) := tables.limits.constant.own
  have limits' : Shown G.p.readable 8 (0x5d0d18#64, 344) := tables.limits.shown
  have barrier := rt.flag
  go_hold limits
  have hold := own.pool.input limits
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  have live := hold.live
  go_keep hold rt.convT64 with v₁ heap₁ ⟨some₁, held₁, unseen₁, box₁, value₁⟩
  replace own := own.keep (hold.less (by region)) bytes (by region)
  replace hold := hold.unseen unseen₁ live
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  replace live := hold.live
  go_keep hold rt.sprintf _ _ _ [(v₁ 10, 8), (0x5d0d18#64, 344)] 2 with q heap₂ ⟨short, text, _⟩
  · simp only [Nat.reduceMul]
    region
  · intro i lt
    interval_cases i <;>
      simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, addLiterals, BitVec.add_zero] <;>
      exact .number _ 8 (by decide) (by region) (by region)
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
  go_meet_keep hold 0x2accf2 [10 ↦ v 10] with w heap₄
  replace own := own.keep (hold.less (by region)) bytes (by region)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep (hold.less (by region)) same (by region)
  go_return
  exact fail _ _ s W (by simp only [readPut]; decide) (site.made own now)

end BtcLean.Impl.ISA.RV64.Decode
