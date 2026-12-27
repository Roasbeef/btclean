import BtcLean.Impl.ISA.RV64.Decode.CanPreallocate
import BtcLean.Impl.ISA.RV64.Decode.Items
import BtcLean.Impl.ISA.RV64.Decode.OwnNew
import BtcLean.Impl.ISA.RV64.Decode.ReadVarInt
import BtcLean.Impl.ISA.RV64.Decode.TxErrors

/-!
  # The loop over the witnesses in btcd's transaction reader

  Checked claims:

  * `leads_stackStep`: one step of the loop reads the witness of one input or returns an
    error.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W R : List (Word × Nat)} {f A P pc : Word} {cost spare k c : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}

/-- The registers and the variables at the start of a step. The array at `A` has `c`
inputs, and the array at `P` has their addresses. X8 has the index `i`, X5 has the
address of the pointer `i`, and X11 has the number of staged bytes. -/
structure StackRegs (G : Program) (r : Nat → Word) (P : Word) (c i total : Nat)
    (u : Nat → Word) (m : Memory) : Prop where
  /-- The number of inputs. -/
  count : readLE m (r 2 + 18446744073709551424#64) 8 = BitVec.ofNat 64 c
  /-- The stack pointer. -/
  u2 : u 2 = r 2 + 18446744073709551136#64
  /-- The address of the pointer. -/
  u5 : u 5 = P + BitVec.ofNat 64 (8 * i)
  /-- The transaction. -/
  u6 : u 6 = r 10
  /-- The number of inputs. -/
  u7 : u 7 = BitVec.ofNat 64 c
  /-- The index. -/
  u8 : u 8 = BitVec.ofNat 64 i
  /-- The number of staged bytes. -/
  u11 : u 11 = BitVec.ofNat 64 total
  /-- The thread. -/
  u27 : u 27 = G.thread

set_option maxRecDepth 65536 in
/-- The loop reads the next witness. -/
theorem leads_stackStep (site : TxSite G S pool r start ws old) {i : Nat}
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k W m s bs)
    (perm : W.Perm ((A, 96 * c) :: R)) (cells : (P, 8 * c) ∈ R)
    (rows : Owned G.p.readable G.p.writable 8 (A, 96 * c))
    (ptrs : Owned G.p.readable G.p.writable 8 (P, 8 * c)) (lt : i < c) (few : c < 2 ^ 32)
    (ptr : readLE m (P + BitVec.ofNat 64 (8 * i)) 8 = A + BitVec.ofNat 64 (96 * i))
    (reserve : 8 * G.fee ≤ spare) (regs : StackRegs G r P c i s.used u m)
    (fail : Codec.decode (α := CountedList (CountedList UInt8)) bs = none →
      ∀ q heap t N, q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ (w : CountedList (CountedList UInt8)) rest d heap t ps k' v,
      Codec.decode bs = some (w, rest) →
      TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k' ((d, 24 * w.val.length) :: W) heap t rest →
      Owned G.p.readable G.p.writable 8 (d, 24 * w.val.length) →
      ItemsRead G heap d t.kept w.val ps →
      readLE heap (A + BitVec.ofNat 64 (96 * i) + 64#64) 8 = d →
      readLE heap (A + BitVec.ofNat 64 (96 * i) + 72#64) 8 = BitVec.ofNat 64 w.val.length →
      readLE heap (A + BitVec.ofNat 64 (96 * i) + 80#64) 8 = BitVec.ofNat 64 w.val.length →
      Same (r 10, 64) m heap → (∀ q ∈ s.kept, Same q m heap) →
      Except W (A + BitVec.ofNat 64 (96 * i) + 64#64, 24) m heap → Inside s.kept t.kept →
      t.used = s.used + (w.val.map fun y => y.val.length).sum →
      StackRegs G r P c (i + 1) t.used v heap →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3004#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3004#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have fit : 96 * i + 96 ≤ 96 * c := by omega
  obtain ⟨L, apart, sub, over, others⟩ := exists_cut perm st.pairs fit (by omega)
  have pairs := st.pairs
  replace st := st.over sub apart
  have cell := word_owned ptrs lt
  have row := elem_owned (size := 12) rows lt
  dsimp only [Nat.reduceMul] at row
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have rt := site.lib.rt
  have tables := site.lib.tables
  have barrier := rt.flag
  have ready := site.ready
  obtain ⟨count, u2, u5, u6, u7, u8, u11, u27⟩ := regs
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have last := txStackNext.loaded (code .txDecode)
  have bad := txStackShort.loaded (code .txDecode)
  have worse := txStackReturn.loaded (code .txDecode)
  have near := txStackStart.loaded (code .txDecode)
  obtain ⟨now', own'⟩ := own.take (T := [_]) now
  have parts := own.parts (T := [_])
  unfold txFrame txRanges at own'
  unfold txFrame txRanges txDepth at now'
  simp only [List.cons_append, List.nil_append] at now' own'
  generalize elem : A + BitVec.ofNat 64 (96 * i) = e at *
  have inP : (P, 8 * c) ∈ L := others _ cells
  have cellIn : Inside [(P + BitVec.ofNat 64 (8 * i), 8)] L := fun q mem x hit => by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, inP, RV64.Chain.part_slice (by omega) x hit⟩
  have far : Away (P + BitVec.ofNat 64 (8 * i), 8) _ := fun q mem x hit hit' => by
    obtain ⟨v, one, two⟩ := cellIn _ (.head _) x hit
    exact own'.pool.away v (List.mem_append_right _ (List.mem_append_right _ one)) q mem x two hit'
  clear now own
  rename' now' => now, own' => own
  generalize slot : P + BitVec.ofNat 64 (8 * i) = z at *
  unfold txFrame txRanges at parts
  have far₁ := parts.2 _ (.head _)
  unfold txRanges txDepth at ready
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have own₄ := site.args.self
  have own₅ := site.args.buf
  go_rest 480
  go_run
  rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
  go_run
  have hold := own.pool
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  have saved := same_next (K := s.kept) (W := L) (fun _ _ _ _ => rfl) same fun _ => id
  go_keep hold leads_readVarInt (bs := bs) rt site.lib.gl site.lib.tables with q heap got
  · exact table
  · exact buffer.same (by region)
  replace own := own.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => id
  unfold VarIntOut at got
  rcases found : CompactSize.decode bs with _ | ⟨n, tail⟩
  · rw [found] at got
    go_run
    rw [ite_eq_right got]
    go_run
    go_return
    obtain ⟨now, own⟩ := own.put (ks := txFrame r :: txRanges r) (T := [_]) now parts
    exact fail (counted_empty found) _ _ s _ (by simpa only [readPut] using got)
      (site.made own now)
  rw [found] at got
  obtain ⟨yes, buffer', count'⟩ := got
  have less := count_takes found
  have paid := Nat.mul_le_mul_right G.fee less
  rw [Nat.succ_mul] at paid
  replace whole := whole.same code jumps (by region) (by region) (by region)
  rw [counted_found found] at fail
  simp only [counted_found found] at next
  replace fail : decodeElems (α := CountedList UInt8) n.toNat tail = .none → ∀ q heap t N,
      q 10 ≠ 0#64 → ArenaMade G m₀ heap (r 8) old N t → out q heap :=
    fun h => fail (by rw [h]; rfl)
  obtain ⟨h, size⟩ : ∃ h, h = n.toNat := ⟨_, rfl⟩
  replace count' : q 10 = BitVec.ofNat 64 h := by
    rw [count', size, show n.toNat = n.toBitVec.toNat from rfl, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have wide : h < 2 ^ 64 := size ▸ n.toNat_lt
  rw [← size] at fail next
  go_run
  refine leads_branch (fun high => ?_) fun low => ?_
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide] at high
    obtain ⟨now, own⟩ := own.put (ks := txFrame r :: txRanges r) (T := [_]) now parts
    refine txError_items site reserve _ heap s tail _ _ (⟨now, own, whole, buffer', by omega,
      by omega⟩ : TxState G S r _ f 64 spare _ _ _ _ _) ?_ ?_
      (fail (elems_short (least := 1) (fun x t rest h => by have := item_takes h; omega)
        (by omega)))
    all_goals simp only [readPut]
  replace low : h ≤ 4000000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide] at low
    omega
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  replace saved := same_next saved same fun _ => id
  have live := hold.live
  go_keep hold leads_canPreallocate (bs := tail) (least := 1) site.lib.gl tables with q₁ heap₁ got
  · exact table
  · exact buffer'.same (by region)
  replace own := own.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => id
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide] at got
  by_cases enough : h * 1 ≤ tail.length
  swap
  · rw [ite_eq_right enough] at got
    go_run
    rw [ite_eq_right got.2]
    go_run
    go_return
    obtain ⟨now, own⟩ := own.put (ks := txFrame r :: txRanges r) (T := [_]) now parts
    exact fail (elems_short (least := 1) (fun x t rest h => by have := item_takes h; omega)
      (by omega)) _ _ s _ (by simpa only [readPut] using got.2) (site.made own now)
  rw [ite_eq_left enough] at got
  obtain ⟨one, two⟩ := got
  have type : Within S.I (0x498640#64, 48) := tables.bytes.own
  have size₁ : readLE S.start 0x498640#64 8 = 24#64 :=
    tables.bytes.read 0 8 24 (by decide)
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace own := own.keep hold same₁ (by region)
  replace saved := same_next saved same₁ fun _ => id
  replace live := hold.live
  go_keep hold rt.makeSlice _ _ _ 24 h h 8 with q₂ heap₂ ⟨new₁, held₁, zero₁⟩
  replace own := (own.keep (hold.less (by region)) bytes (by region)).cons now (by region)
    (by region) new₁ (by region) live
  replace saved := same_next saved bytes fun _ => id
  replace now := now.less (w' := (txFrame r :: txRanges r) ++ [(e, 96)])
    (l' := (txFrame r :: txRanges r) ++ [(e, 96)])
    (n' := []) (by unfold txFrame txRanges; simp only [List.cons_append, List.nil_append]; region)
    (by unfold txFrame txRanges; simp only [List.cons_append, List.nil_append]; region)
    (by region) le_rfl le_rfl
  unfold txFrame txRanges at now
  simp only [List.cons_append, List.nil_append] at now
  replace hold := own.pool
  go_run
  go_meet_keep hold 0x2acb22 [5 ↦ BitVec.ofNat 64 h, 6 ↦ e, 10 ↦ q₂ 10] with v heap₃
  replace own := own.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => .tail _
  replace hold := own.pool
  go_run 242
  refine leads_hold hold now (by region) (by region) fun hold now same₂ => ?_
  replace own := own.keep hold same₂ (by region)
  replace saved := same_next saved same₂ fun _ => .tail _
  obtain ⟨now, own⟩ := own.put (ks := txFrame r :: txRanges r) (T := [_]) now parts
  have least : 48 * (tail.length - h) + 16 * tail.length + 48 * h = 64 * tail.length := by omega
  refine leads_items site (d := q₂ 10) (e := e) (n := h) (f := f) (rate := 16)
    (spare := spare + 48 * (tail.length - h)) (R := (e, 96) :: L) held₁ (.head _)
    ⟨row.aligned, row.read⟩ (by omega) (by omega) (by omega) h 0 (Nat.zero_add h) _ _ s tail _ []
    (fun _ => 0#64) ⟨now, own.perm (.swap _ _ _), whole.same code jumps
      (by region) (by region) (by region), buffer'.same (by region), by omega, by omega⟩ rfl
    ⟨fun j lt => absurd lt (Nat.not_lt_zero j), fun j lt => absurd lt (Nat.not_lt_zero j),
      fun j lt => absurd lt (Nat.not_lt_zero j)⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ fail ?_
  rotate_right
  · intro ys rest heap' t ps k' v' found' st items same' inside used slots cell' regs
    obtain ⟨made, -, input, array, size', v2, v5, v7, v8, v27⟩ := regs
    have st₀ := st
    obtain ⟨now, own, ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩, -, -,
      -⟩ := st
    have last := txStackNext.loaded (code .txDecode)
    have near := txItemStep.loaded (code .txDecode)
    unfold txFrame txRanges txDepth at now
    have slot₁ := (slots.read (a := r 2 + 18446744073709551416#64) (n := 8) (by region))
    have slot₂ := (slots.read (a := r 2 + 18446744073709551424#64) (n := 8) (by region))
    have slot₃ := (cell'.read (a := r 2 + 18446744073709551552#64) (n := 8) (by region))
    go_run
    rw [ite_eq_left le_rfl]
    go_run 18
    have size'' : ys.length = h := decodeElems_length _ _ _ _ found'
    have few' : ys.length < 2 ^ 64 := by omega
    have inputs := same' (e, 96) (.tail _ (List.mem_append_right _ (.head _)))
    have before : Same (e, 64) m (storeLE 8 heap₃ (e + 64#64) (q₂ 10)) := by region
    have behind : Same (e + 88#64, 8) m (storeLE 8 heap₃ (e + 64#64) (q₂ 10)) := by region
    have outer {x : Word} : Hits (e, 96) x → ¬ Hits (e + 64#64, 24) x →
        Hits (e, 64) x ∨ Hits (e + 88#64, 8) x := by
      unfold Hits
      bv_omega
    have rest' : ∀ q ∈ s.kept ++ L, Same q m heap' := fun q mem x hit =>
      (same' q (.tail _ ((List.mem_append.mp mem).elim (List.mem_append_left _)
        fun mem => List.mem_append_right _ (.tail _ mem))) x hit).trans (saved q mem x hit)
    have tx' : Same (r 10, 64) m (storeLE 8 heap₃ (e + 64#64) (q₂ 10)) := by region
    have enough' := elems_take (least := 1)
      (fun x t rest h => by have := item_takes h; omega) found'
    have st₁ := st₀.over_cons over pairs
    have budget' := st₁.budget
    replace st₁ : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k'
        ((q₂ 10, 24 * h) :: W) heap' t rest :=
      ⟨st₁.now, st₁.own, st₁.frame, st₁.buffer, st₁.short, by omega⟩
    subst size''
    refine next ⟨ys, few'⟩ rest (q₂ 10) heap' t ps _ _ ?_ st₁ held₁ items
      array size' ?_ (fun x hit => (same' _ (.head _) x hit).trans (tx' x hit))
      (fun q mem => rest' q (List.mem_append_left _ mem)) ?_ inside used
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [found']
      simp only [Option.bind_some, CountedList.ofList?_eq_some few', Option.map_some]
    · refine (inputs.read (a := e + 80#64) (n := 8) (by region)).trans ?_
      rv_fact
    · intro q mem x hit off
      obtain ⟨u, at_, hit⟩ := over q mem x hit
      rcases List.mem_cons.mp at_ with rfl | at_
      · refine (inputs x hit).trans ?_
        exact (outer hit off).elim (before x) (behind x)
      · exact rest' u (List.mem_append_right _ at_) x hit
    all_goals rv_fact
    · rw [← slot, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
    · rw [BitVec.ofNat_add]
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
