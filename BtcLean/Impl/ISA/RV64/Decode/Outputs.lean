import BtcLean.Impl.ISA.RV64.Decode.OutputStart
import BtcLean.Impl.ISA.RV64.Decode.ReadVarInt

/-!
  # All outputs in btcd's transaction reader

  Checked claims:

  * `leads_outputRows`: behind the count, the function reads the outputs or returns an
    error.
  * `leads_outputs`: behind the inputs, the function reads all outputs or returns an
    error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc : Word} {cost spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

/-- The transaction has read all its outputs. The array at `A` has them, and the array
at `P` has their addresses. Their scripts are in the script buffer `t`. -/
structure OutputsRead (G : Program) (r : Nat → Word) (A P : Word) (xs : List TxOut)
    (ps : Nat → Word) (heap : Memory) (t : Arena) : Prop where
  /-- The program may write the array of outputs. -/
  rows : Owned G.p.readable G.p.writable 8 (A, 32 * xs.length)
  /-- The program may write the array of pointers. -/
  cells : Owned G.p.readable G.p.writable 8 (P, 8 * xs.length)
  /-- There are not many outputs. -/
  few : xs.length ≤ 3728271
  /-- The outputs. -/
  read : RowsRead 32 OutputFields (fun x : TxOut => x.scriptPubKey.code.val) heap A P t.kept xs ps
  /-- The program may read the staged scripts. -/
  shown : ∀ j, ∀ lt : j < xs.length,
    Shown G.p.readable 1 (ps j, xs[j].scriptPubKey.code.val.length)
  /-- The address of the array of pointers. -/
  ptr : readLE heap (r 10 + 32#64) 8 = P
  /-- Its length. -/
  len : readLE heap (r 10 + 40#64) 8 = BitVec.ofNat 64 xs.length
  /-- Its capacity. -/
  cap : readLE heap (r 10 + 48#64) 8 = BitVec.ofNat 64 xs.length

/-- An output only depends on its own bytes and on its script. -/
theorem output_framed : Framed 32 OutputFields fun x : TxOut => x.scriptPubKey.code.val := by
  intro a p x m heap h one two
  exact ⟨(one.read (by region)).trans h.value, (one.read (by region)).trans h.ptr,
    (one.read (by region)).trans h.len, (one.read (by region)).trans h.cap,
    fun i lt => (two.byte lt).trans (h.script i lt)⟩

/-- The script can still be read. -/
theorem output_made : Framed 32 (OutputMade G) fun x : TxOut => x.scriptPubKey.code.val :=
  fun a p x m heap h one two => ⟨output_framed a p x m heap h.1 one two, h.2⟩

set_option maxRecDepth 65536 in
/-- Behind the count of the outputs, the function reads all outputs. -/
theorem leads_outputRows (site : TxSite G S pool r start ws old) {c : Nat}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 (spare + 2 * G.fee) k W m s bs)
    (low : c ≤ 3728271) (count : u 10 = BitVec.ofNat 64 c)
    (total : readLE m (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 s.used)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (reserve : 8 * G.fee ≤ spare)
    (fail : decodeElems (α := TxOut) c bs = .none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ A P xs rest heap t ps k' v, decodeElems c bs = some (xs, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k'
        ((A, 32 * xs.length) :: (P, 8 * xs.length) :: W) heap t rest →
      OutputsRead G r A P xs ps heap t → (∀ q ∈ s.kept ++ W, Same q m heap) →
      Inside s.kept t.kept → Same (r 10, 4) m heap → Same (r 10 + 8#64, 24) m heap →
      t.used = s.used + (xs.map fun x => x.scriptPubKey.code.val.length).sum →
      readLE heap (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 t.used →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 6 = r 10 →
      v 11 = BitVec.ofNat 64 t.used →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2202#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 1570#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have small := st.short
  have short {l : Nat} (few : bs.length < l * 9) : decodeElems (α := TxOut) l bs = .none :=
    elems_short (fun x t rest h => by have := output_takes h; omega) few
  refine leads_outputStart site st low count total u2 u27 (fun few => fail (short few)) ?_
  clear count total u2 u27
  intro enough A P heap k' v st' regs rows cells same version outputs cap
  refine leads_records output_made (leads_outputStep site rows cells (by omega) (by omega)
    (by omega)) (by omega) (by omega) (fun _ _ _ _ _ => trivial) c 0 (by omega) k' heap s bs v []
        (fun _ => 0#64) st' rfl ⟨fun j lt => (nomatch lt), fun j lt => (nomatch lt),
          fun j lt => (nomatch lt)⟩ (fun _ _ _ => trivial) regs fail ?_
  intro xs rest heap' t ps k'' v' found st'' read same' inside used regs'
  have len := decodeElems_length _ _ _ _ found
  subst len
  replace same' := List.forall_mem_cons.mp same'
  obtain ⟨now, own, frame, buffer, short', budget⟩ := st''
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, space, arena⟩ := frame
  obtain ⟨count, made, ins, size, u2, u5, u6, u7, u8, u9, u10, u11, u27⟩ := regs'
  have near := txOutputStep.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  go_rest 480
  go_run
  rw [ite_eq_left (Nat.le_refl _)]
  go_run 2202
  have hold := own.pool
  refine leads_hold hold now (by region) (by region) fun hold now last => ?_
  replace own := own.keep hold last (by region)
  have takes := elems_take (least := 9) (fun x t rest h => by have := output_takes h; omega) found
  replace read := RowsRead.same read output_made (heap := storeLE 8 heap'
      (r 2 + 18446744073709551256#64) (BitVec.ofNat 64 t.used))
    (last _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
    (last _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.head _)))))
    (fun q mem => last _ (List.mem_append_right _ (List.mem_append_left _ mem)))
    fun q mem x hit => ⟨q, mem, hit⟩
  refine next A P xs rest _ t ps k'' _ found ⟨now, own, whole.same code jumps
    (by region) (by region) (by region), buffer.same (by region), short', by omega⟩ ⟨rows, cells,
      low, ⟨fun j lt => (read.items j lt).1, read.inside, read.ptrs⟩,
        fun j lt => (read.items j lt).2, ?_, ?_, ?_⟩ ?_ inside ?_ ?_ used ?_ ?_ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · refine .trans (b := readLE heap' (r 10 + 48#64) 8) (by rv_fact) ?_
    exact (same'.1.read (by region)).trans cap
  · intro q mem x hit
    refine .trans ?_ ((same'.2 q mem x hit).trans (same q mem x hit))
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨u, one, two⟩ := inside q mem x hit
      exact last u (List.mem_append_right _ (List.mem_append_left _ one)) x two
    · exact last q (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ mem)))) x hit
  · have store : Same (r 10, 4) heap' (storeLE 8 heap' (r 2 + 18446744073709551256#64)
        (BitVec.ofNat 64 t.used)) := by region
    exact fun x hit => (store x hit).trans ((same'.1 x (Nat.lt_of_lt_of_le hit (show 4 ≤ 64 by decide))).trans
      (version x hit))
  · have store : Same (r 10 + 8#64, 24) heap' (storeLE 8 heap' (r 2 + 18446744073709551256#64)
        (BitVec.ofNat 64 t.used)) := by region
    exact fun x hit => (store x hit).trans ((same'.1 x (by
      unfold Hits at *; dsimp only at *; bv_omega)).trans (outputs x hit))
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact

set_option maxRecDepth 65536 in
/-- Behind the inputs, the function reads the vector of outputs. -/
theorem leads_outputs (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k W m s bs)
    (total : readLE m (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 s.used)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (reserve : 8 * G.fee ≤ spare)
    (fail : Codec.decode (α := CountedList TxOut) bs = .none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ A P (ys : CountedList TxOut) rest heap t ps k' v,
      Codec.decode bs = some (ys, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k'
        ((A, 32 * ys.val.length) :: (P, 8 * ys.val.length) :: W) heap t rest →
      OutputsRead G r A P ys.val ps heap t → (∀ q ∈ s.kept ++ W, Same q m heap) →
      Inside s.kept t.kept → Same (r 10, 4) m heap → Same (r 10 + 8#64, 24) m heap →
      t.used = s.used + (ys.val.map fun x => x.scriptPubKey.code.val.length).sum →
      readLE heap (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 t.used →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 6 = r 10 →
      v 11 = BitVec.ofNat 64 t.used →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2202#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 1362#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, frame, buffer, small, budget⟩ := st
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txOutputCount.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  go_rest 480
  go_run
  have hold := own.pool
  go_keep hold leads_readVarInt (bs := bs) rt site.lib.gl site.lib.tables with q heap got
  · exact table
  replace own := own.keep hold bytes (by region)
  unfold VarIntOut at got
  rcases found : CompactSize.decode bs with _ | ⟨n, tail⟩
  · rw [found] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    exact fail (counted_empty found) _ _ s W (by simpa only [readPut] using got)
      (site.made own now)
  rw [found] at got
  obtain ⟨yes, buffer', count⟩ := got
  have less := count_takes found
  have paid := Nat.mul_le_mul_right G.fee less
  rw [Nat.succ_mul] at paid
  have saved := same_next (K := s.kept) (W := W) (fun _ _ _ _ => rfl) bytes fun _ => id
  replace whole := whole.same code jumps (by region) (by region) (by region)
  have total' : readLE heap (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 s.used := by
    rv_fact
  have version : Same (r 10, 4) m heap := by region
  have inputs : Same (r 10 + 8#64, 24) m heap := by region
  have st' {spare' : Nat} (le : spare' ≤ spare + 5 * G.fee) :
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare' (k - 3 * G.fee) W heap s tail :=
    ⟨now, own, whole, buffer', by omega, by omega⟩
  rw [counted_found found] at fail
  simp only [counted_found found] at next
  have none : decodeElems (α := TxOut) n.toNat tail = .none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap := fun h => fail (by rw [h]; rfl)
  obtain ⟨c, size⟩ : ∃ c, c = n.toNat := ⟨_, rfl⟩
  have count' : q 10 = BitVec.ofNat 64 c := by
    rw [count, size, show n.toNat = n.toBitVec.toNat from rfl, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [← size] at none next
  go_run
  refine leads_branch (fun low => ?_) fun high => ?_
  swap
  · replace high : ¬c ≤ 3728271 := by rwa [size]
    refine txError_outputs site (by omega) _ heap s tail _ W (st' (by omega)) ?_ ?_
      (none (elems_short (least := 9) (fun x t rest h => by have := output_takes h; omega)
        (by omega)))
    all_goals simp only [readPut]
  replace low : c ≤ 3728271 := by rwa [size]
  refine leads_outputRows site (st' (by omega)) low ?_ total' ?_ ?_ reserve none ?_
  · rw [count] at count'
    simpa only [readPut] using count'
  · simp only [readPut]
  · simp only [readPut]
  intro A P xs rest heap' t ps k' v rows st'' read same inside one two used total'' v2 v27 v6 v11
  have few : xs.length < 2 ^ 64 := by have := read.few; omega
  refine next A P ⟨xs, few⟩ rest heap' t ps k' v ?_ st'' read (fun q mem x hit => ?_) inside
    (fun x hit => (one x hit).trans (version x hit))
      (fun x hit => (two x hit).trans (inputs x hit)) used total'' v2 v27 v6 v11
  · rw [rows, Option.bind_some, CountedList.ofList?_eq_some few]
    rfl
  · exact (same q mem x hit).trans (saved q mem x hit)

end BtcLean.Impl.ISA.RV64.Decode
