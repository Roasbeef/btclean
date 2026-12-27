import BtcLean.Impl.ISA.RV64.Decode.InputStart

/-!
  # All inputs in btcd's transaction reader

  Checked claims:

  * `leads_inputs`: behind the count of the inputs, the function reads all inputs or
    returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f pc : Word} {cost spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

/-- The transaction has read all its inputs. The array at `A` has them, and the array
at `P` has their addresses. Their scripts are in the script buffer `t`. -/
structure InputsRead (G : Program) (r : Nat → Word) (A P : Word) (xs : List TxIn)
    (ps : Nat → Word) (heap : Memory) (t : Arena) : Prop where
  /-- The program may write the array of inputs. -/
  rows : Owned G.p.readable G.p.writable 8 (A, 96 * xs.length)
  /-- The program may write the array of pointers. -/
  cells : Owned G.p.readable G.p.writable 8 (P, 8 * xs.length)
  /-- There are not many inputs. -/
  few : xs.length ≤ 818401
  /-- The inputs. -/
  read : RowsRead 96 InputFields (fun x : TxIn => x.scriptSig.code.val) heap A P t.kept xs ps
  /-- The program may read the staged scripts. -/
  shown : ∀ j, ∀ lt : j < xs.length,
    Shown G.p.readable 1 (ps j, xs[j].scriptSig.code.val.length)
  /-- The address of the array of pointers. -/
  ptr : readLE heap (r 10 + 8#64) 8 = P
  /-- Its length. -/
  len : readLE heap (r 10 + 16#64) 8 = BitVec.ofNat 64 xs.length
  /-- Its capacity. -/
  cap : readLE heap (r 10 + 24#64) 8 = BitVec.ofNat 64 xs.length

/-- An input only depends on its own bytes and on its script. -/
theorem input_framed : Framed 96 (InputMade G) fun x : TxIn => x.scriptSig.code.val := by
  intro a p x m heap ⟨⟨h, zero⟩, shown⟩ one two
  exact ⟨⟨⟨fun i lt => (one.byte (Nat.lt_of_lt_of_le lt (by
      rw [Hash256.bytes, x.prevout.txid.length_val]; decide))).trans (h.hash i lt),
    (one.read (by region)).trans h.index, (one.read (by region)).trans h.ptr,
    (one.read (by region)).trans h.len, (one.read (by region)).trans h.cap,
    fun i lt => (two.byte lt).trans (h.script i lt), (one.read (by region)).trans h.sequence⟩,
    zeros_same zero fun y hit => one y (by unfold Hits at *; dsimp only at *; bv_omega)⟩, shown⟩

set_option maxRecDepth 65536 in
/-- Behind the count of the inputs, the function reads all inputs. -/
theorem leads_inputs (site : TxSite G S pool r start ws old) {n : UInt64}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 (spare + 2 * G.fee) k W m s bs)
    (count : u 5 = n.toBitVec) (none : s.used = 0)
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread)
    (reserve : 8 * G.fee ≤ spare)
    (fail : decodeElems (α := TxIn) n.toNat bs = .none → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ A P xs rest heap t ps k' v, decodeElems n.toNat bs = some (xs, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k'
        ((A, 96 * xs.length) :: (P, 8 * xs.length) :: W) heap t rest →
      InputsRead G r A P xs ps heap t →
      (∀ j < xs.length, InputBlank (A + BitVec.ofNat 64 (96 * j)) heap) →
      (∀ q ∈ s.kept ++ W, Same q m heap) →
      Inside s.kept t.kept → Same (r 10, 4) m heap → Same (r 10 + 32#64, 32) m heap →
      t.used = (xs.map fun x => x.scriptSig.code.val.length).sum →
      readLE heap (r 2 + 18446744073709551256#64) 8 = BitVec.ofNat 64 t.used →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 1362#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 532#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have small := st.short
  have short {l : Nat} (few : bs.length < l * 41) : decodeElems (α := TxIn) l bs = .none :=
    elems_short (fun x t rest h => by have := input_takes h; omega) few
  obtain ⟨c, size⟩ : ∃ c, c = n.toNat := ⟨_, rfl⟩
  have count' : u 5 = BitVec.ofNat 64 c := by
    rw [count, size, show n.toNat = n.toBitVec.toNat from rfl, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  rw [← size] at fail next
  have code := st.frame.code
  go_run
  refine leads_branch (fun low => ?_) fun high => ?_
  swap
  · replace high : ¬c ≤ 818401 := by rwa [size]
    refine txError_inputs site (by omega) k m s bs _ W st ?_ ?_ (fail (short (by omega)))
    all_goals simp only [readPut]
  replace low : c ≤ 818401 := by rwa [size]
  refine leads_inputStart site st low ?_ none ?_ ?_ (fun few => fail (short few)) ?_
  · rw [count] at count'
    simpa only [readPut] using count'
  · simp only [readPut]
  · simp only [readPut]
  clear count count' u2 u27 code
  intro enough A P heap k' v st' zero regs rows cells same version outputs cap
  refine leads_records input_framed (leads_inputStep site rows cells (by omega) (by omega)
    (by omega)) (by omega) (by omega) (fun a m heap zero same => zeros_same zero fun y hit =>
      same y (by unfold Hits at *; dsimp only at *; bv_omega)) c 0 (by omega) k' heap s bs v []
        (fun _ => 0#64) st' rfl ⟨fun j lt => (nomatch lt), fun j lt => (nomatch lt),
          fun j lt => (nomatch lt)⟩ ?_ (by rwa [none]) fail ?_
  · intro j _ lt i less
    have := zero (96 * j + 64 + i) (by omega)
    rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← Nat.add_assoc]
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
  have near := txInputStep.loaded (code .txDecode)
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  go_rest 480
  go_run
  rw [ite_eq_left (Nat.le_refl _)]
  go_run 1362
  have hold := own.pool
  refine leads_hold hold now (by region) (by region) fun hold now last => ?_
  replace own := own.keep hold last (by region)
  have takes := elems_take (least := 41) (fun x t rest h => by have := input_takes h; omega) found
  replace read := RowsRead.same read input_framed (heap := storeLE 8 heap'
      (r 2 + 18446744073709551256#64) (BitVec.ofNat 64 t.used))
    (last _ (List.mem_append_right _ (List.mem_append_right _ (.head _))))
    (last _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.head _)))))
    (fun q mem => last _ (List.mem_append_right _ (List.mem_append_left _ mem)))
    fun q mem x hit => ⟨q, mem, hit⟩
  refine next A P xs rest _ t ps k'' _ found ⟨now, own, whole.same code jumps
    (by region) (by region) (by region), buffer.same (by region), short', by omega⟩ ⟨rows, cells,
      low, ⟨fun j lt => (read.items j lt).1.1, read.inside, read.ptrs⟩,
        fun j lt => (read.items j lt).2, ?_, ?_, ?_⟩ (fun j lt => (read.items j lt).1.2) ?_
        inside ?_ ?_ (by rwa [none, Nat.zero_add] at used) ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · refine .trans (b := readLE heap' (r 10 + 24#64) 8) (by rv_fact) ?_
    exact (same'.1.read (by region)).trans cap
  · intro q mem x hit
    refine .trans ?_ ((same'.2 q mem x hit).trans (same q mem x hit))
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨u, one, two⟩ := inside q mem x hit
      exact last u (List.mem_append_right _ (List.mem_append_left _ one)) x two
    · exact last q (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ mem)))) x hit
  · have store : Same (r 10, 4) heap' (storeLE 8 heap' (r 2 + 18446744073709551256#64)
        (BitVec.ofNat 64 t.used)) := by region
    exact fun x hit => (store x hit).trans ((same'.1 x
      (Nat.lt_of_lt_of_le hit (show 4 ≤ 64 by decide))).trans (version x hit))
  · have store : Same (r 10 + 32#64, 32) heap' (storeLE 8 heap' (r 2 + 18446744073709551256#64)
        (BitVec.ofNat 64 t.used)) := by region
    exact fun x hit => (store x hit).trans ((same'.1 x (by
      unfold Hits at *; dsimp only at *; bv_omega)).trans (outputs x hit))
  · rv_fact
  · rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Decode
