import BtcLean.Impl.ISA.RV64.Decode.InputLink
import BtcLean.Impl.ISA.RV64.Decode.LoopItems

/-!
  # The copy of all inputs

  Checked claims:

  * `leads_copyInputs`: the function copies the scripts and the witnesses of all inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m M : Memory}
  {ws old W : List (Word × Nat)} {f pc Z P A : Word} {cost k T n i t : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {done todo cells : List (Word × List UInt8)} {x : Nat → List UInt8} {D : Nat → Word}
  {c : Nat → Nat} {y : Nat → Nat → List UInt8}

set_option maxRecDepth 65536 in
/-- Behind the last input, the function goes to the outputs. -/
private theorem leads_lastInput (site : TxSite G S pool r start ws old)
    (st : CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) m s bs)
    (count : readLE m (r 10 + 16#64) 8 = BitVec.ofNat 64 n)
    (u5 : u 5 = r 10) (u6 : u 6 = BitVec.ofNat 64 n)
    (next : ∀ v, v 2 = u 2 → v 27 = u 27 → v 5 = u 5 → v 10 = u 10 → v 12 = u 12 →
      v 6 = 0#64 → v 7 = u 7 →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, v, m⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2354#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, all, frame, buffer⟩ := st
  have ready := site.ready
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyInput.loaded (code .txDecode)
  have near₂ := txCopyOutput.loaded (code .txDecode)
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  go_rest 480
  go_run
  rw [ite_eq_left (Int.le_refl _)]
  go_run 14
  exact next _ rfl rfl rfl rfl rfl rfl rfl

/-- The function copies the inputs from input `i`. -/
theorem leads_copyInputs (site : TxSite G S pool r start ws old)
    (count : readLE M (r 10 + 16#64) 8 = BitVec.ofNat 64 n)
    (head : readLE M (r 10 + 8#64) 8 = P) (few : n < 2 ^ 32)
    (links : ∀ j < n, InputLink G W M cells P (A + BitVec.ofNat 64 (96 * j)) (D j) j (c j))
    (next : ∀ done heap v,
      CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k Z T W M done todo heap s bs →
      done ++ todo = cells → v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread →
      v 5 = r 10 → v 6 = 0#64 → v 7 = BitVec.ofNat 64 (cellBytes done) →
      v 10 = Z → v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out))
    (loop : CopyLoop G S r ⟨r 2, ws, cost, m₀⟩ f k Z T W M done
      (inputCells A x D c y i t ++ todo) m s bs)
    (all : done ++ (inputCells A x D c y i t ++ todo) = cells) (last : i + t = n)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 (cellBytes done))
    (u10 : u 10 = Z) (u12 : u 12 = BitVec.ofNat 64 T) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2354#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  induction t generalizing done m u i with
  | zero =>
    obtain rfl : i = n := last
    exact leads_lastInput site loop.state ((loop.msg.read (by region)).trans count) u5 u6
      fun v v2 v27 v5 v10 v12 v6 v7 => next done m v loop all (v2.trans u2) (v27.trans u27)
        (v5.trans u5) v6 (v7.trans u7) (v10.trans u10) (v12.trans u12)
  | succ t step =>
    rw [inputCells, List.cons_append, List.append_assoc] at loop all
    have link := links i (by omega)
    have mem : (A + BitVec.ofNat 64 (96 * i) + 40#64, x i) ∈ cells := by simp [← all]
    obtain ⟨p, staged⟩ := loop.next
    refine leads_copyInput site loop.state staged loop.plan.room loop.plan.small loop.plan.array
      loop.slots ((loop.msg.read (by region)).trans count)
      ((loop.msg.read (by region)).trans head) (by omega) few
      (((loop.keep link.inQ (all ▸ link.farQ)).read (by region)).trans link.link) rfl link.shownQ
      link.shownE link.inQ (link.farQ _ mem) u2 u27 u5 u6 u7 u10 u12
      fun heap v state one msg slots index offset v2 v27 v5 v6 v7 v8 v9 v10 v12 => ?_
    have all' := all
    rw [← List.singleton_append, ← List.append_assoc] at all'
    have loop' := loop.step state one msg slots
    refine leads_copyItems site link.farQ link.farE (fun done heap v loop all => ?_) loop' all'
      (Nat.zero_add _) (link.path loop' all' count head (by omega) few index offset) v2 v27 v5 v6
      v7 ?_ v9 v10 v12
    · exact step loop all (by omega)
    · rw [v8]
      simp [cellBytes]

end BtcLean.Impl.ISA.RV64.Decode
