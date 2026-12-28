import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Decode.CutTwo
import BtcLean.Impl.ISA.RV64.Decode.ItemFields
import BtcLean.Impl.ISA.RV64.Decode.OwnRecord
import BtcLean.Impl.ISA.RV64.Decode.PoolMove
import BtcLean.Impl.ISA.RV64.Decode.RecordTakes
import BtcLean.Impl.ISA.RV64.Decode.RowsRead
import BtcLean.Impl.ISA.RV64.Decode.TxWindows

/-!
  # The loop over the witness items in btcd's transaction reader

  Checked claims:

  * `leads_itemStep`: one step of the loop reads one witness item or returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old R : List (Word × Nat)} {f d e pc : Word} {cost rate spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

/-- The registers and the variables at the start of a step. The input at `e` gets `n`
witness items, and the array at `d` has their slices. X7 has the index `i`, and X8 has the
number of staged bytes. -/
structure ItemRegs (G : Program) (r : Nat → Word) (d e : Word) (n i total : Nat)
    (u : Nat → Word) (m : Memory) : Prop where
  /-- The frame has the number of items. -/
  count : readLE m (r 2 + 18446744073709551216#64) 8 = BitVec.ofNat 64 n
  /-- The function has allocated the whole array before the loop. -/
  made : readLE m (r 2 + 18446744073709551440#64) 8 = 1#64
  /-- The frame has the address of the input. -/
  input : readLE m (r 2 + 18446744073709551448#64) 8 = e
  /-- The input points to the array of items. -/
  items : readLE m (e + 64#64) 8 = d
  /-- The input has the number of items. -/
  size : readLE m (e + 72#64) 8 = BitVec.ofNat 64 n
  /-- The stack pointer. -/
  u2 : u 2 = r 2 + 18446744073709551136#64
  /-- The number of items. -/
  u5 : u 5 = BitVec.ofNat 64 n
  /-- The number of items that are finished. -/
  u7 : u 7 = BitVec.ofNat 64 i
  /-- The number of bytes in use. -/
  u8 : u 8 = BitVec.ofNat 64 total
  /-- The goroutine. -/
  u27 : u 27 = G.thread

set_option maxRecDepth 65536 in
/-- The loop reads the next witness item. -/
theorem leads_itemStep (site : TxSite G S pool r start ws old) {n i : Nat}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k
      ((d + BitVec.ofNat 64 (24 * i), 24) :: R) m s bs)
    (rows : Owned G.p.readable G.p.writable 8 (d, 24 * n)) (has : (e, 96) ∈ R)
    (shown : Shown G.p.readable 8 (e, 96)) (lt : i < n) (few : n < 2 ^ 32) (two : 2 ≤ rate)
    (reserve : 8 * G.fee ≤ spare) (regs : ItemRegs G r d e n i s.used u m)
    (fail : Codec.decode (α := CountedList UInt8) bs = none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ (x : CountedList UInt8) rest heap t p k' v, Codec.decode bs = some (x, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k'
        ((d + BitVec.ofNat 64 (24 * i), 24) :: R) heap t rest →
      ItemFields (d + BitVec.ofNat 64 (24 * i)) heap p x →
      (∀ q ∈ (r 10, 64) :: (s.kept ++ R), Same q m heap) → Inside s.kept t.kept →
      Inside [(p, x.val.length)] t.kept → Shown G.p.readable 1 (p, x.val.length) →
        t.used = s.used + x.val.length →
      Same (r 2 + 18446744073709551416#64, 16) m heap →
      Same (r 2 + 18446744073709551552#64, 8) m heap →
      ItemRegs G r d e n (i + 1) t.used v heap →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3258#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3258#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have all := site.lib
  have rt := all.rt
  have barrier := rt.flag
  have ready := site.ready
  obtain ⟨count, made, input, items, size, u2, u5, u7, u8, u27⟩ := regs
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have last := txItemReturn.loaded (code .txDecode)
  have near := txItemStep.loaded (code .txDecode)
  obtain ⟨now', own'⟩ := own.take (T := [_]) now
  unfold txFrame txRanges at own'
  unfold txFrame txRanges txDepth at now'
  simp only [List.cons_append, List.nil_append] at now' own'
  have row := elem_owned (size := 3) rows lt
  dsimp only [Nat.reduceMul] at row
  have parts := own.parts (T := [_])
  generalize elem : d + BitVec.ofNat 64 (24 * i) = z at *
  unfold txFrame txRanges at parts
  have far₁ := parts.2 _ (.head _)
  clear now own
  unfold txRanges txDepth at ready
  rename' now' => now, own' => own
  have far₂ : Away (e, 96) _ := own.pool.away _
    (List.mem_append_right _ (List.mem_append_right _ has))
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  go_rest 480
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  refine leads_own own now (by region) (by region) fun own now rest saved => ?_
  unfold Arena.open Arena.free at now rest
  simp only [List.cons_append, List.nil_append] at now rest
  have call := @leads_readScript G S
  unfold scriptRanges Arena.free at call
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
  go_keep rest call rt all.msg all.lib all.gl all.tables all.pools all.pg (s := s)
    (bs := bs) (n := 19) with q heap₂ got
  · exact own.at_
  · exact all.names.item
  · exact all.names.item_shown
  · exact buffer.same (by region)
  have keep : Same (e, 96) m heap₂ := fun x hit =>
    (bytes (e, 96) (List.mem_append_right _ has) x hit).trans
      (saved (e, 96) (List.mem_append_right _ has) x hit)
  replace items := (keep.read (a := e + 64#64) (n := 8) (by region)).trans items
  replace size := (keep.read (a := e + 72#64) (n := 8) (by region)).trans size
  unfold ScriptOut at got
  have after {t : Arena} {p : Word} {n : Nat} := ArenaOwn.after (t := t) (p := p) (n := n)
    (ks := txFrame r :: txRanges r ++ [(z, 24)]) own prior now
  rcases found : Parse.readBytes bs with _ | ⟨xs, tail⟩
  · rw [found] at got
    obtain ⟨no, t, p, l, step, fresh⟩ := got
    obtain ⟨now', own', -⟩ := after step fresh rest bytes paid
    obtain ⟨now', own'⟩ := own'.put (ks := txFrame r :: txRanges r) (T := [_]) now' parts
    go_run
    rw [ite_eq_right no]
    go_run
    go_return
    exact fail (Parse.bytes_none (by unfold Parse.sizeLimit; omega) found) _ _ t _
      (by simpa only [readPut] using no) (site.made own' now')
  rw [found] at got
  obtain ⟨yes, len', cap', buffer', text, t, step, fresh⟩ := got
  obtain ⟨x, rfl, decoded⟩ := Parse.bytes_some found
  have takes := item_takes decoded
  have used := step.used
  obtain ⟨now', own', inside, bytes'⟩ := after step fresh rest bytes paid
  replace next := next x tail
  replace saved := fun q mem x hit => (bytes q mem x hit).trans (saved q mem x hit)
  clear after rest now own fail
  rename' now' => now, own' => own
  unfold txFrame txRanges at own
  unfold txFrame txRanges at now
  simp only [List.cons_append, List.nil_append] at now own
  have hold := own.pool
  have times : 24#64 * BitVec.ofNat 64 i = BitVec.ofNat 64 (24 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run 92
  rw [times, elem]
  go_run
  go_meet_keep hold 0x2aef7e [7 ↦ z, 8 ↦ BitVec.ofNat 64 i, 10 ↦ q 10,
    11 ↦ BitVec.ofNat 64 x.val.length] with v heap
  replace own := own.keep hold bytes (by region)
  have both := bytes
  replace hold := own.pool
  have inner := both (e, 96) (List.mem_append_right _ (List.mem_append_right _ has))
  replace items := (inner.read (a := e + 64#64) (n := 8) (by region)).trans items
  replace size := (inner.read (a := e + 72#64) (n := 8) (by region)).trans size
  go_run 12
  have far₃ : Away (e, 96) _ := own.pool.away _
    (List.mem_append_right _ (List.mem_append_right _ has))
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  obtain ⟨now, own⟩ := own.put (ks := txFrame r :: txRanges r) (T := [_]) now parts
  have rest : ∀ q ∈ t.kept ++ R, Same q heap₂ _ := fun q mem x hit =>
    (same q (List.mem_append_right _ mem) x hit).trans
      (both q (List.mem_append_right _ mem) x hit)
  have held : Same (q 10, x.val.length) heap₂ _ := fun y hit =>
    let ⟨u, mem, hit⟩ := bytes' _ (.head _) y hit
    rest u (List.mem_append_left _ mem) y hit
  replace saved : ∀ q ∈ s.kept ++ R, Same q m _ := fun q mem x hit =>
    ((List.mem_append.mp mem).elim
      (fun mem => let ⟨u, mem, hit⟩ := inside q mem x hit
        rest u (List.mem_append_left _ mem) x hit)
      (fun mem => rest q (List.mem_append_right _ mem) x hit)).trans (saved q mem x hit)
  refine next _ _ _ _ _ decoded ⟨now, own, whole.same code jumps (by region)
    (by region) (by region), buffer'.same (by region), by omega, ?_⟩
    ⟨?_, ?_, ?_, text.same rfl held⟩
    (List.forall_mem_cons.mpr ⟨by region, saved⟩) inside
    bytes' step.own.toShown used ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [used]
    exact (budget_step (d := climb G t.size) (n := x.val.length) (new := tail.length)
      (old := bs.length) two (by omega) budget).2
  all_goals rv_fact
  · rw [BitVec.ofNat_add]
  · rw [used, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Decode
