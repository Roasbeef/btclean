import BtcLean.Impl.ISA.RV64.Decode.CellLists
import BtcLean.Impl.ISA.RV64.Decode.CopyLoop
import BtcLean.Impl.ISA.RV64.Decode.CopyOutput
import BtcLean.Impl.ISA.RV64.Decode.OutputLink
import BtcLean.Impl.ISA.RV64.Decode.OwnRecord

/-!
  # The copy of all outputs

  Checked claims:

  * `leads_copyOutputs`: the function copies the scripts of all outputs and returns.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m M : Memory}
  {ws old W : List (Word × Nat)} {f pc Z O B : Word} {cost k T n i t : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {done cells : List (Word × List UInt8)} {x : Nat → List UInt8}

set_option maxRecDepth 65536 in
/-- Behind the last output, the function returns no error. -/
private theorem leads_lastOutput (site : TxSite G S pool r start ws old)
    (st : CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) m s bs)
    (count : readLE m (r 10 + 40#64) 8 = BitVec.ofNat 64 n)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (u5 : u 5 = r 10) (u6 : u 6 = BitVec.ofNat 64 n)
    (next : ∀ q : Nat → Word, q 10 = 0#64 → ArenaMade G m₀ m (r 8) old ((Z, T) :: W) s →
      out q m) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer⟩ := st
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyOutput.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  go_rest 480
  go_run
  rw [ite_eq_left (Int.le_refl _)]
  go_run
  go_return
  exact next _ (by simp only [readPut]) (site.made own now)

/-- The function copies the outputs from output `i`. -/
theorem leads_copyOutputs (site : TxSite G S pool r start ws old)
    (count : readLE M (r 10 + 40#64) 8 = BitVec.ofNat 64 n)
    (head : readLE M (r 10 + 32#64) 8 = O) (few : n < 2 ^ 32)
    (links : ∀ j < n, OutputLink G W M cells O (B + BitVec.ofNat 64 (32 * j)) j)
    (next : ∀ heap (q : Nat → Word),
      CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k Z T W M cells [] heap s bs → q 10 = 0#64 →
      ArenaMade G m₀ heap (r 8) old ((Z, T) :: W) s → out q heap)
    (loop : CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k Z T W M done (outputCells B x i t) m s bs)
    (all : done ++ outputCells B x i t = cells) (last : i + t = n)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 (cellBytes done))
    (u10 : u 10 = Z) (u12 : u 12 = BitVec.ofNat 64 T) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  induction t generalizing done m u i with
  | zero =>
    obtain rfl : i = n := last
    obtain rfl : done = cells := (List.append_nil _).symm.trans all
    exact leads_lastOutput site loop.state ((loop.msg.read (by region)).trans count) u2 u27 u5 u6
      fun q => next m q loop
  | succ t step =>
    rw [outputCells] at loop all
    have link := links i (by omega)
    have mem : (B + BitVec.ofNat 64 (32 * i) + 8#64, x i) ∈ cells := by simp [← all]
    obtain ⟨p, staged⟩ := loop.next
    refine leads_copyOutput site loop.state staged loop.plan.room loop.plan.small loop.plan.array
      loop.slots ((loop.msg.read (by region)).trans count)
      ((loop.msg.read (by region)).trans head) (by omega) few
      (((loop.keep link.inQ (all ▸ link.farQ)).read (by region)).trans link.link) rfl link.shownQ
      link.shownB link.inQ (link.farQ _ mem) u2 u27 u5 u6 u7 u10 u12
      fun heap v state one msg slots v2 v27 v5 v6 v7 v10 v12 => ?_
    refine step (loop.step state one msg slots) (by rw [← all, List.append_assoc]; rfl)
      (by omega) v2 v27 v5 v6 ?_ v10 v12
    rw [v7]
    simp [cellBytes]

end BtcLean.Impl.ISA.RV64.Decode
