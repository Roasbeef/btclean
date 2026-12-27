import BtcLean.Impl.ISA.RV64.Decode.CellLists
import BtcLean.Impl.ISA.RV64.Decode.CopyItem
import BtcLean.Impl.ISA.RV64.Decode.CopyLoop

/-!
  # The copy of one witness

  Checked claims:

  * `leads_copyItems`: the function copies all items of a witness.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m M : Memory}
  {ws old W : List (Word × Nat)} {f pc Z P e d : Word} {cost k T n i c j t : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {done todo : List (Word × List UInt8)} {x : Nat → List UInt8}

set_option maxRecDepth 65536 in
/-- Behind the last item, the function goes to the next input. -/
private theorem leads_lastItem (site : TxSite G S pool r start ws old)
    (st : CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) m s bs)
    (path : ItemPath G r W Z T P e d n i c m)
    (u5 : u 5 = r 10) (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 c)
    (u9 : u 9 = BitVec.ofNat 64 (8 * i))
    (next : ∀ v, v 2 = u 2 → v 27 = u 27 → v 5 = u 5 → v 10 = u 10 → v 12 = u 12 →
      v 6 = BitVec.ofNat 64 (i + 1) → v 7 = u 8 →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2354#64, v, m⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, all, frame, buffer⟩ := st
  obtain ⟨⟨slot₁, slot₂⟩, index, offset, count, head, link, size, array, lt, few, small,
    shownQ, shownE, inQ, inE⟩ := path
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyItem.loaded (code .txDecode)
  have near₂ := txCopyInput.loaded (code .txDecode)
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  go_rest 480
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_left (Int.le_refl _)]
  go_run 4
  refine next _ rfl rfl rfl rfl rfl (BitVec.ofNat_add _ _).symm rfl

/-- The function copies the items of a witness from item `j`. -/
theorem leads_copyItems (site : TxSite G S pool r start ws old)
    {cells : List (Word × List UInt8)}
    (farQ : ∀ b ∈ cells, Apart (P + BitVec.ofNat 64 (8 * i), 8) (b.1, 24))
    (farE : ∀ b ∈ cells, Apart (e + 64#64, 24) (b.1, 24))
    (next : ∀ done heap v,
      CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k Z T W M done todo heap s bs →
      done ++ todo = cells → v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread →
      v 5 = r 10 → v 6 = BitVec.ofNat 64 (i + 1) → v 7 = BitVec.ofNat 64 (cellBytes done) →
      v 10 = Z → v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2354#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out))
    (loop : CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k Z T W M done (itemCells d x j t ++ todo) m s bs)
    (all : done ++ (itemCells d x j t ++ todo) = cells) (last : j + t = c)
    (path : ItemPath G r W Z T P e d n i c m)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 j)
    (u8 : u 8 = BitVec.ofNat 64 (cellBytes done)) (u9 : u 9 = BitVec.ofNat 64 (8 * i))
    (u10 : u 10 = Z) (u12 : u 12 = BitVec.ofNat 64 T) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  induction t generalizing done m u j with
  | zero =>
    obtain rfl : j = c := last
    refine leads_lastItem site loop.state path u5 u6 u7 u9 fun v v2 v27 v5 v10 v12 v6 v7 =>
      next done m v loop all (v2.trans u2) (v27.trans u27) (v5.trans u5) v6 (v7.trans u8)
        (v10.trans u10) (v12.trans u12)
  | succ t step =>
    rw [itemCells, List.cons_append] at loop all
    have mem : (d + BitVec.ofNat 64 (24 * j), x j) ∈ cells := by simp [← all]
    obtain ⟨p, staged⟩ := loop.next
    refine leads_copyItem site loop.state staged loop.plan.room loop.plan.small loop.plan.array
      path (by omega) rfl (farQ _ mem) (farE _ mem) u2 u27 u5 u6 u7 u8 u9 u10 u12
      fun heap v state one msg path v2 v27 v5 v6 v7 v8 v9 v10 v12 => ?_
    refine step (loop.step state one msg path.slots) (by rw [← all, List.append_assoc]; rfl)
      (by omega) path v2 v27 v5 v6 v7 ?_ v9 v10 v12
    rw [v8]
    simp [cellBytes]

end BtcLean.Impl.ISA.RV64.Decode
