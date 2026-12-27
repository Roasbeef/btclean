import BtcLean.Impl.ISA.RV64.Decode.OutputStart
import BtcLean.Impl.ISA.RV64.Decode.ReadVarInt

/-!
  # All outputs in btcd's transaction reader

  Checked claims:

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
  refine leads_records output_framed (leads_outputStep site rows cells (by omega) (by omega)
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
  refine next A P xs rest _ t ps k'' _ found ⟨now, own, whole.same code jumps
    (by region) (by region) (by region), buffer.same (by region), short', by omega⟩ ⟨rows, cells,
      low, ?_, ?_, ?_, ?_⟩ ?_ inside ?_ ?_ used ?_ ?_ ?_ ?_ ?_
  · refine RowsRead.same read output_framed ?_ ?_ (fun q mem => ?_) fun q mem x hit => ⟨q, mem, hit⟩
    · exact last _ (List.mem_append_right _ (List.mem_append_right _ (.head _)))
    · exact last _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.head _))))
    · exact last _ (List.mem_append_right _ (List.mem_append_left _ mem))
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

end BtcLean.Impl.ISA.RV64.Decode
