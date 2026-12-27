import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.OwnRecord
import BtcLean.Impl.ISA.RV64.Decode.RecordTakes
import BtcLean.Impl.ISA.RV64.Decode.RowsRead

/-!
  # The loop over the inputs in btcd's transaction reader

  Checked claims:

  * `leads_inputStep`: one step of the loop reads one input or returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f A P pc : Word} {cost rate spare k : Nat} {s : Arena}
  {bs : List UInt8} {out : (Nat → Word) → Memory → Prop}

/-- An input that the reader has filled. It has no witness yet. -/
def InputMade (a : Word) (m : Memory) (p : Word) (x : TxIn) : Prop :=
  InputFields a m p x ∧ Zeros m (a + 64#64) 24

/-- The registers and the variables at the start of a step. X11 has the number of
staged bytes, X9 the index `i` of `c` and X10 the array `A`. -/
structure InputRegs (r : Nat → Word) (A P : Word) (c i total : Nat) (u : Nat → Word)
    (m : Memory) : Prop where
  count : readLE m (r 2 + 18446744073709551368#64) 8 = BitVec.ofNat 64 c
  made : readLE m (r 2 + 18446744073709551440#64) 8 = 1#64
  ins : readLE m (r 10 + 8#64) 8 = P
  size : readLE m (r 10 + 16#64) 8 = BitVec.ofNat 64 c
  u2 : u 2 = r 2 + 18446744073709551136#64
  u5 : u 5 = BitVec.ofNat 64 c
  u6 : u 6 = r 10
  u7 : u 7 = BitVec.ofNat 64 c
  u8 : u 8 = BitVec.ofNat 64 c
  u9 : u 9 = BitVec.ofNat 64 i
  u10 : u 10 = A
  u11 : u 11 = BitVec.ofNat 64 total

set_option maxRecDepth 65536 in
/-- The loop reads the next input. -/
theorem leads_inputStep (site : TxSite G S pool r start ws old) {u : Nat → Word}
    {c i total : Nat}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k
      ((A + BitVec.ofNat 64 (96 * i), 96) :: (P + BitVec.ofNat 64 (8 * i), 8) :: W) m s bs)
    (rows : Owned G.p.readable G.p.writable 8 (A, 96 * c))
    (cells : Owned G.p.readable G.p.writable 8 (P, 8 * c)) (lt : i < c) (few : c < 2 ^ 32)
    (zero : Zeros m (A + BitVec.ofNat 64 (96 * i) + 64#64) 24) (two : 2 ≤ rate)
    (reserve : 8 * G.fee ≤ spare)
    (regs : InputRegs r A P c i total u m) (thread : u 27 = G.thread)
    (fail : Codec.decode (α := TxIn) bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ (x : TxIn) rest heap t p k' v, Codec.decode bs = some (x, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k'
        ((A + BitVec.ofNat 64 (96 * i), 96) :: (P + BitVec.ofNat 64 (8 * i), 8) :: W) heap t
          rest → InputMade (A + BitVec.ofNat 64 (96 * i)) heap p x →
      readLE heap (P + BitVec.ofNat 64 (8 * i)) 8 = A + BitVec.ofNat 64 (96 * i) →
      (∀ q ∈ (r 10, 64) :: (s.kept ++ W), Same q m heap) → Inside s.kept t.kept →
      Inside [(p, x.scriptSig.code.val.length)] t.kept → t.used = s.used + x.scriptSig.code.val.length →
      InputRegs r A P c (i + 1) (total + x.scriptSig.code.val.length) v heap →
      v 27 = G.thread → Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 988#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 988#64, u, m⟩ (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have all := site.lib
  have args := site.args
  have ready := site.ready
  obtain ⟨count, made, ins, size, u2, u5, u6, u7, u8, u9, u10, u11⟩ := regs
  have u27 := thread
  have rt := all.rt
  have barrier := rt.flag
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  obtain ⟨now', own'⟩ := own.take (T := [_, _]) now
  unfold txFrame txRanges at own'
  unfold txFrame txRanges txDepth at now'
  simp only [List.cons_append, List.nil_append] at now' own'
  have row := elem_owned (size := 12) rows lt
  have cell := word_owned cells lt
  dsimp only [Nat.reduceMul] at row
  have parts := own.parts (T := [_, _])
  generalize elem : A + BitVec.ofNat 64 (96 * i) = e at *
  generalize slot : P + BitVec.ofNat 64 (8 * i) = z at *
  unfold txFrame txRanges at parts
  have far₁ := parts.2 _ (.head _)
  have far₂ := parts.2 _ (.tail _ (.head _))
  have apart := (List.pairwise_cons.mp parts.1).1 _ (.head _)
  clear now own
  unfold txRanges txDepth at ready
  rename' now' => now, own' => own
  have own₂ := args.spill
  have own₃ := args.tx
  have own₄ := args.self
  have own₅ := args.buf
  go_rest 480
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  have shift : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have times : 96#64 * BitVec.ofNat 64 i = BitVec.ofNat 64 (96 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  rw [shift, times, elem, slot]
  have hold := own.pool
  go_meet_keep hold 0x2ac352 [18 ↦ z, 14 ↦ e, 6 ↦ r 10] with v heap
  replace own := own.keep hold bytes (by region)
  clear hold
  go_run
  refine leads_own own now (by region) (by region) fun own now rest saved => ?_
  unfold Arena.open Arena.free at now rest
  simp only [List.cons_append, List.nil_append] at now rest
  have call := @leads_readTxIn G S
  unfold inputRanges Arena.free at call
  have kept := bytes
  have away₁ : Away (s.array, 8 * s.room) _ := own.pool.away _ (by simp [Arena.open])
  have away₂ : Away s.free _ := own.pool.away _ (by simp [Arena.open])
  have away₃ : Apart (s.array, 8 * s.room) s.free := by
    have := own.pairs
    unfold Arena.open at this
    exact (List.pairwise_cons.mp this).1 _ (.head _)
  unfold Arena.free at away₂ away₃
  have paid : scriptCost G s ≤ k := by
    unfold scriptCost
    omega
  have prior := now
  replace now := prior
  have within : s.used + bs.length ≤ arenaLimit := by
    unfold arenaLimit
    omega
  go_keep rest call rt all.msg all.lib all.gl all.tables all.names all.pools all.pg (s := s)
    (bs := bs) with q heap₂ got
  · exact own.at_
  · exact table
  · exact buffer.same (by region)
  go_run 1272
  unfold RecordOut at got
  have record {t : Arena} {p : Word} {n : Nat} := ArenaOwn.record (t := t) (p := p) (n := n)
    (ks := txFrame r :: txRanges r) (T := [(e, 96), (z, 8)]) own parts prior now
  rcases found : Codec.decode (α := TxIn) bs with _ | ⟨x, tail⟩
  · rw [found] at got
    obtain ⟨no, t, p, n, step, fresh⟩ := got
    obtain ⟨now', own', -⟩ := record step fresh rest bytes paid
    rw [ite_eq_right no]
    go_run
    go_return
    exact fail found _ _ t _ (by simpa only [readPut] using no) (site.made own' now')
  · rw [found] at got
    obtain ⟨yes, buffer', t, p, step, fresh, fields⟩ := got
    obtain ⟨now', own', inside, bytes'⟩ := record step fresh rest bytes paid
    have takes := input_takes found
    have used := step.used
    have len := fields.len
    replace next := next x tail heap₂ t p
    dsimp only at used bytes'
    generalize x.scriptSig.code.val.length = l at *
    rw [ite_eq_left yes]
    go_run 988
    refine next _ _ found ⟨now', own', whole.same code jumps (by region)
      (by region) (by region), buffer', by omega, ?_⟩ ⟨fields, ?_⟩ ?_ ?_ inside bytes' used
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · rw [used]
      exact (budget_step (d := climb G t.size) (n := l) (new := tail.length) (old := bs.length)
        two (by omega) budget).2
    · exact zeros_same zero (by region)
    · rv_fact
    · refine List.forall_mem_cons.mpr ⟨by region, fun q mem => ?_⟩
      exact fun x hit => (bytes q mem x hit).trans ((saved q mem x hit).trans
        (kept q (List.mem_append_right _ mem) x hit))
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
    · rv_fact
      rw [BitVec.ofNat_add]
    · rv_fact
    · simp only [readPut]
      rw [BitVec.add_comm, ← BitVec.ofNat_add]
    · rv_fact

end BtcLean.Impl.ISA.RV64.Decode
