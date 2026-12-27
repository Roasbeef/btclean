import BtcLean.Impl.ISA.RV64.Decode.CanPreallocate
import BtcLean.Impl.ISA.RV64.Decode.InputLoop
import BtcLean.Impl.ISA.RV64.Decode.OwnNew
import BtcLean.Impl.ISA.RV64.Decode.TxErrors

/-!
  # The inputs in btcd's transaction reader

  Checked claims:

  * `leads_inputStart`: the function makes the arrays for the inputs or returns an error.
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
/-- The function makes the arrays for `c` inputs. -/
theorem leads_inputStart (site : TxSite G S pool r start ws old) {c : Nat}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 (spare + 2 * G.fee) k W m s bs)
    (few : c ≤ 818401) (count : u 5 = BitVec.ofNat 64 c) (none : s.used = 0)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (fail : bs.length < c * 41 → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : c * 41 ≤ bs.length → ∀ A P heap k' v,
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 58 (spare + (6 * bs.length - 208 * c)) k'
        ((A, 96 * c) :: (P, 8 * c) :: W) heap s bs → Zeros heap A (96 * c) →
      InputRegs G r A P c 0 0 v heap → Owned G.p.readable G.p.writable 8 (A, 96 * c) →
      Owned G.p.readable G.p.writable 8 (P, 8 * c) → (∀ q ∈ s.kept ++ W, Same q m heap) →
      Same (r 10, 4) m heap → Same (r 10 + 32#64, 32) m heap →
      readLE heap (r 10 + 24#64) 8 = BitVec.ofNat 64 c →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 988#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 714#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txInputStart.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  go_rest 480
  have barrier := rt.flag
  have hold := own.pool
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  have saved := same_next (K := s.kept) (W := W) (fun _ _ _ _ => rfl) same fun _ => id
  have live := hold.live
  go_keep hold leads_canPreallocate (bs := bs) (least := 41) site.lib.gl tables with q₁ heap₁ got
  · exact table
  · exact buffer.same (by region)
  replace own := own.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => id
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at got
  by_cases enough : c * 41 ≤ bs.length
  swap
  · rw [ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got.2]
    go_run
    go_return
    exact fail (by omega) _ _ s W (by simpa only [readPut] using got.2) (site.made own now)
  rw [ite_eq_left enough] at got
  obtain ⟨one, two⟩ := got
  have type₁ : Within S.I (0x532940#64, 48) := tables.input.own
  have type₂ : Within S.I (0x4c1240#64, 48) := tables.inputPointer.own
  have size₁ : readLE S.start 0x532940#64 8 = 96#64 :=
    tables.input.read 0 8 96 (by decide)
  have size₂ : readLE S.start 0x4c1240#64 8 = 8#64 :=
    tables.inputPointer.read 0 8 8 (by decide)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace own := own.keep hold same₁ (by region)
  replace saved := same_next saved same₁ fun _ => id
  replace live := hold.live
  go_keep hold rt.makeSlice _ _ _ 96 c c 8 with q₂ heap₂ ⟨new₁, held₁, zero₁⟩
  replace own := (own.keep (hold.less (by region)) bytes (by region)).cons now (by region)
    (by region) new₁ (by region) live
  replace saved := same_next saved bytes fun _ => id
  replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
    (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
    (by region) le_rfl le_rfl
  unfold txFrame txRanges at now
  replace hold := own.pool
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₂ => ?_
  replace own := own.keep hold same₂ (by region)
  replace saved := same_next saved same₂ fun _ => .tail _
  replace zero₁ := zeros_same zero₁ (same₂ (q₂ 10, 96 * c) (by simp))
  replace live := hold.live
  go_keep hold rt.makeSlice _ _ _ 8 c c 8 with q₃ heap₃ ⟨new₂, held₂, zero₂⟩
  replace own := (own.keep (hold.less (by region)) bytes (by region)).cons now (by region)
    (by region) new₂ (by region) live
  replace saved := same_next saved bytes fun _ => .tail _
  replace zero₁ := zeros_same zero₁ (bytes (q₂ 10, 96 * c) (by simp))
  replace now := now.less (w' := txFrame r :: txRanges r) (l' := txFrame r :: txRanges r)
    (n' := []) (by unfold txFrame txRanges; region) (by unfold txFrame txRanges; region)
    (by region) le_rfl le_rfl
  unfold txFrame txRanges at now
  replace hold := own.pool
  go_run
  go_meet_keep hold 0x2ac20a [5 ↦ BitVec.ofNat 64 c, 6 ↦ r 10, 10 ↦ q₃ 10] with v heap
  replace own := own.keep hold bytes (by region)
  replace saved := same_next saved bytes
    fun _ mem => .tail _ (.tail _ mem)
  replace zero₁ := zeros_same zero₁ (bytes (q₂ 10, 96 * c) (by simp))
  go_run 274
  refine leads_hold hold now (by region) (by region) fun hold now same₄ => ?_
  replace own := own.keep hold same₄ (by region)
  replace saved := same_next saved same₄
    fun _ mem => .tail _ (.tail _ mem)
  replace zero₁ := zeros_same zero₁ (same₄ (q₂ 10, 96 * c) (by simp))
  refine next enough (q₂ 10) (q₃ 10) _ _ _ ⟨now, own.perm (.swap _ _ _), whole.same code jumps
    (by region) (by region) (by region), buffer.same (by region), short, by omega⟩ zero₁
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ held₁ held₂ saved (by region)
        (by region) (by rv_fact)
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
