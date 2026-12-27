import BtcLean.Impl.ISA.RV64.Decode.CopyWindows
import BtcLean.Impl.ISA.RV64.Decode.TxRead

/-!
  # The witnesses in btcd's transaction reader

  Behind the outputs, the function reads the witnesses if the transaction has a flag. It
  refuses a flag without a witness.

  Checked claims:

  * `leads_hasWitness`: the function continues if there is a witness and returns an error
    otherwise.
  * `leads_noWitness`: there is nothing to read without a flag.
  * `leads_witnesses`: with a flag, the function reads all witnesses.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W : List (Word × Nat)} {f A P B O pc : Word} {cost rate spare k : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {ins : List TxIn} {wits : List WitnessStack} {outs : List TxOut} {ps qs D : Nat → Word}
  {Q : Nat → Nat → Word}

set_option maxRecDepth 65536 in
/-- The function looks for a witness in the last `n` inputs. -/
theorem leads_hasWitness (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k W m s bs)
    (cells : Owned G.p.readable G.p.writable 8 (P, 8 * wits.length))
    (rows : Owned G.p.readable G.p.writable 8 (A, 96 * wits.length))
    (few : wits.length < 2 ^ 32) (read : StacksRead G m A s.kept wits D Q)
    (table : ∀ j < wits.length,
      readLE m (P + BitVec.ofNat 64 (8 * j)) 8 = A + BitVec.ofNat 64 (96 * j))
    (fail : (¬∃ w ∈ wits, w.NonEmpty) → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : (∃ w ∈ wits, w.NonEmpty) → ∀ v, v 2 = r 2 + 18446744073709551136#64 →
      v 27 = G.thread → v 11 = u 11 → Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2238#64, v, m⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    ∀ n i, i + n = wits.length → (∀ j, ∀ lt : j < wits.length, j < i → ¬wits[j].NonEmpty) →
      ∀ v, v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 11 = u 11 →
      v 5 = P + BitVec.ofNat 64 (8 * i) → v 7 = BitVec.ofNat 64 wits.length →
      v 8 = BitVec.ofNat 64 i → Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 3754#64, v, m⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, own, ⟨code, jumps, back, flag, tx, table', self, enc, buf, len, cap, arena⟩, -, -,
    -⟩ := st
  have near := txHasWitness.loaded (code .txDecode)
  have gl := site.lib.gl
  have ready := site.ready
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  go_rest 480
  have shown := gl.superfluous_shown
  have within := gl.superfluous_own
  have value := gl.superfluous
  intro n
  induction n with
  | zero =>
    intro i eq none v v2 v27 v11 v5 v7 v8
    obtain rfl : i = wits.length := eq
    go_run
    rw [ite_eq_left (Int.le_refl _)]
    go_run
    go_return
    refine fail (fun ⟨w, mem, full⟩ => ?_) _ _ s W ?_ (site.made own now)
    · obtain ⟨j, lt, rfl⟩ := List.mem_iff_getElem.mp mem
      exact none j lt lt full
    · simp only [readPut]
      decide
  | succ n ih =>
    intro i eq none v v2 v27 v11 v5 v7 v8
    have lt : i < wits.length := by omega
    have ptr := table i lt
    have size := read.len i lt
    have cell := word_owned cells lt
    have row := elem_owned (size := 12) rows lt
    dsimp only [Nat.reduceMul] at row
    generalize elem : A + BitVec.ofNat 64 (96 * i) = e at *
    generalize slot : P + BitVec.ofNat 64 (8 * i) = z at *
    go_run
    rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run
    refine leads_branch (fun zero => ?_) fun full => ?_
    · go_run 22
      refine ih (i + 1) (by omega) (fun j low less => ?_) _ ?_ ?_ ?_ ?_ ?_ ?_
      · by_cases last : j = i
        · subst last
          have small := wits[j].property
          have none := congrArg BitVec.toNat zero
          simp only [BitVec.toNat_ofNat] at none
          rw [Nat.mod_eq_of_lt small] at none
          exact fun full => full (List.eq_nil_of_length_eq_zero none)
        · exact none j low (by omega)
      all_goals rv_fact
      · rw [← slot, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
      · rw [BitVec.ofNat_add]
    · go_run
      refine next ⟨wits[i], List.getElem_mem lt, fun empty => full ?_⟩ _ ?_ ?_ ?_
      · rw [empty]
        rfl
      all_goals rv_fact

/-- The slices of the witnesses are in the array of the inputs. -/
theorem InStacks.inside {c : Nat} {x : Word} (h : InStacks A c x) : Hits (A, 96 * c) x := by
  obtain ⟨j, lt, hit⟩ := h
  rw [stackCell_eq] at hit
  exact RV64.Chain.part_slice (by omega) x hit

/-- Empty ranges may stand in front of the ranges of a state. -/
theorem TxState.empty {V : List (Word × Nat)} (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare
    k W m s bs) (empty : ∀ q ∈ V, q.2 = 0) :
    TxState G S r ⟨r 2, ws, cost, m₀⟩ f rate spare k (V ++ W) m s bs := by
  have no {q : Word × Nat} (mem : q ∈ V) {x : Word} (hit : Hits q x) : False := by
    unfold Hits at hit
    rw [empty q mem] at hit
    exact Nat.not_lt_zero _ hit
  refine st.over (fun q mem x hit => ?_) (List.pairwise_append.mpr ⟨?_, st.pairs,
    fun q mem _ _ x hit => (no mem hit).elim⟩)
  · exact (List.mem_append.mp mem).elim (fun mem => (no mem hit).elim) fun mem => ⟨q, mem, hit⟩
  · exact List.pairwise_iff_getElem.mpr fun i j lt _ _ x hit =>
      (no (List.getElem_mem lt) hit).elim

/-- What the function does behind the witnesses. -/
def BehindWitnesses (G : Program) (S : Given) (r : Nat → Word) (ws : List (Word × Nat))
    (cost spare : Nat) (m₀ m : Memory) (f A P B O pc : Word) (W : List (Word × Nat))
    (ins : List TxIn) (outs : List TxOut) (ps qs : Nat → Word) (s : Arena)
    (wits : List WitnessStack) (rest : List UInt8) (out : (Nat → Word) → Memory → Prop) : Prop :=
  ∀ heap t D Q k v,
    TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k
      (stackRanges D wits ++ (arrayRanges A P B O ins.length outs.length ++ W)) heap t rest →
    TxRead G r A P B O ins wits outs ps qs D Q heap t →
    Same (r 10, 64) m heap → (∀ q ∈ s.kept ++ W, Same q m heap) → Inside s.kept t.kept →
    t.used = s.used + (wits.map fun y => (y.val.map fun z => z.val.length).sum).sum →
    v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 11 = BitVec.ofNat 64 t.used →
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2238#64, v, heap⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out)

set_option maxRecDepth 65536 in
/-- Without a flag there is nothing to read. -/
theorem leads_noWitness (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k
      (arrayRanges A P B O ins.length outs.length ++ W) m s bs)
    (inputs : InputsRead G r A P ins ps m s)
    (blank : ∀ j < ins.length, InputBlank (A + BitVec.ofNat 64 (96 * j)) m)
    (outputs : OutputsRead G r B O outs qs m s) (shown : Shown G.p.readable 1 (f, 1))
    (none : readLE m f 1 = 0#64) (u2 : u 2 = r 2 + 18446744073709551136#64)
    (u27 : u 27 = G.thread) (u11 : u 11 = BitVec.ofNat 64 s.used)
    (next : BehindWitnesses G S r ws cost spare m₀ m f A P B O pc W ins outs ps qs s
      (List.replicate ins.length ⟨[], by simp⟩) bs out) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2202#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have st₀ := st
  obtain ⟨now, own, ⟨code, jumps, back, flag, tx, table', self, enc, buf, len, cap, arena⟩, -, -,
    -⟩ := st
  have near := txWitness.loaded (code .txDecode)
  have ready := site.ready
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  go_rest 480
  go_run 36
  refine next m s (fun _ => 0#64) (fun _ _ => 0#64) k _ (st₀.empty ?_)
    ⟨List.length_replicate, inputs, outputs, .blank blank⟩ (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun q mem x hit => ⟨q, mem, hit⟩) ?_ ?_ ?_ ?_
  · intro q mem
    unfold stackRanges at mem
    obtain ⟨j, lt, rfl⟩ := List.mem_mapIdx.mp mem
    simp
  · simp
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- With a flag, the function reads all witnesses. One of them must have an item. -/
theorem leads_witnesses (site : TxSite G S pool r start ws old)
    (st : TxState G S r ⟨r 2, ws, cost, m₀⟩ f 64 spare k
      (arrayRanges A P B O ins.length outs.length ++ W) m s bs)
    (inputs : InputsRead G r A P ins ps m s) (outputs : OutputsRead G r B O outs qs m s)
    (shown : Shown G.p.readable 1 (f, 1)) (full : readLE m f 1 ≠ 0#64)
    (reserve : 8 * G.fee ≤ spare) (u2 : u 2 = r 2 + 18446744073709551136#64)
    (u6 : u 6 = r 10) (u27 : u 27 = G.thread) (u11 : u 11 = BitVec.ofNat 64 s.used)
    (fail : (∀ wits rest, decodeElems (α := WitnessStack) ins.length bs = some (wits, rest) →
      ¬∃ w ∈ wits, w.NonEmpty) → ∀ q heap t N, q 10 ≠ 0#64 →
      ArenaMade G m₀ heap (r 8) old N t → out q heap)
    (next : ∀ wits rest, decodeElems (α := WitnessStack) ins.length bs = some (wits, rest) →
      (∃ w ∈ wits, w.NonEmpty) → BehindWitnesses G S r ws cost spare m₀ m f A P B O pc W ins outs
        ps qs s wits rest out) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2202#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have small := inputs.few
  have head := inputs.ptr
  have count := inputs.len
  obtain ⟨now, own, frame, buffer, short, budget⟩ := st
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table', self, enc, buf, len, cap, arena⟩ := frame
  have near := txWitness.loaded (code .txDecode)
  have ready := site.ready
  unfold txRanges txDepth at ready
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  go_rest 480
  go_run
  rw [ite_eq_right full]
  go_run
  have hold := own.pool
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace own := own.keep hold same (by region)
  have msg : Same (r 10, 64) m (storeLE 8 m (r 2 + 18446744073709551424#64)
    (BitVec.ofNat 64 ins.length)) := by region
  have saved := same_next (K := s.kept) (W := arrayRanges A P B O ins.length outs.length ++ W)
    (fun _ _ _ _ => rfl) same fun _ => id
  have perm : (arrayRanges A P B O ins.length outs.length ++ W).Perm ((A, 96 * ins.length) ::
      (B, 32 * outs.length) :: (O, 8 * outs.length) :: (P, 8 * ins.length) :: W) := by
    unfold arrayRanges
    exact ((List.Perm.swap _ _ _).cons _).trans (.swap _ _ _)
  have pairs := (perm.pairwise_iff fun h => h.symm).mp own.others
  have inA : (A, 96 * ins.length) ∈ arrayRanges A P B O ins.length outs.length ++ W :=
    perm.mem_iff.mpr (.head _)
  have inP : (P, 8 * ins.length) ∈ arrayRanges A P B O ins.length outs.length ++ W :=
    perm.mem_iff.mpr (.tail _ (.tail _ (.tail _ (.head _))))
  refine leads_stacks site perm (.tail _ (.tail _ (.head _))) inputs.rows inputs.cells (by omega)
    reserve ins.length 0 (Nat.zero_add _) k _ s bs _ [] (fun _ => 0#64) (fun _ _ => 0#64)
    ⟨now, own, whole.same code jumps (by region) (by region) (by region), buffer.same (by region),
      short, budget⟩ rfl ⟨fun j lt => (nomatch lt), fun j lt => (nomatch lt),
        fun j lt => (nomatch lt), fun j lt => (nomatch lt), fun j lt => (nomatch lt)⟩ ?_
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · intro j lt
    refine .trans (Same.read (r := (P, 8 * ins.length)) ?_ (RV64.Chain.part_slice (by omega)))
      (inputs.read.ptrs j lt)
    exact saved _ (List.mem_append_right _ inP)
  all_goals try rv_fact
  · exact fun none => fail fun wits rest some => by rw [none] at some; cases some
  intro wits rest heap t D Q k' v found st read tx' kept other inside used regs
  rw [List.nil_append] at st read
  have count' := decodeElems_length _ _ _ _ found
  replace other : Outside (arrayRanges A P B O ins.length outs.length ++ W)
      (InStacks A ins.length) m heap := fun q mem x hit off =>
    (other q mem x hit off).trans (saved q (List.mem_append_right _ mem) x hit)
  replace kept : ∀ q ∈ s.kept, Same q m heap := fun q mem x hit =>
    (kept q mem x hit).trans (saved q (List.mem_append_left _ mem) x hit)
  replace tx' : Same (r 10, 64) m heap := fun x hit => (tx' x hit).trans (msg x hit)
  have far {q : Word × Nat} (mem : q ∈ (B, 32 * outs.length) :: (O, 8 * outs.length) ::
      (P, 8 * ins.length) :: W) : Same q m heap := by
    refine other.same (fun u one x hit => ?_) fun x hit bad => ?_
    · obtain rfl := List.mem_singleton.mp one
      exact ⟨u, perm.mem_iff.mpr (.tail _ mem), hit⟩
    · exact (List.pairwise_cons.mp pairs).1 q mem x bad.inside hit
  replace inputs := inputs.outside inA inP
    ((List.pairwise_cons.mp pairs).1 _ (.tail _ (.tail _ (.head _)))) other kept inside
    fun x hit => tx' x (RV64.Chain.part_slice (o := 8) (by decide) x hit)
  replace outputs := outputs.same (far (.head _)) (far (.tail _ (.head _))) kept inside
    fun x hit => tx' x (RV64.Chain.part_slice (o := 32) (by decide) x hit)
  have table (j : Nat) (lt : j < wits.length) :=
    inputs.read.ptrs j (Nat.lt_of_lt_of_eq lt count')
  have final v (v2 : v 2 = r 2 + 18446744073709551136#64) (v27 : v 27 = G.thread)
      (v11 : v 11 = BitVec.ofNat 64 t.used) (some : ∃ w ∈ wits, w.NonEmpty) :=
    next wits rest found some heap t D Q k' v st ⟨count', inputs, outputs, read⟩ tx'
      (List.forall_mem_append.mpr ⟨kept, fun q mem => far (.tail _ (.tail _ (.tail _ mem)))⟩)
      inside used v2 v27 v11
  have st₁ := st
  have head := inputs.ptr
  have count := inputs.len
  obtain ⟨now, own, ⟨code, jumps, back, flag, tx, table', self, enc, buf, len, cap, arena⟩, -, -,
    -⟩ := st
  obtain ⟨-, v2, v5, v6, v7, v8, v11, v27⟩ := regs
  have near := txStackStart.loaded (code .txDecode)
  have last := txHasWitness.loaded (code .txDecode)
  unfold txFrame txRanges at own
  unfold txFrame txRanges txDepth at now
  go_run
  rw [ite_eq_left (Int.le_refl _)]
  go_run 22
  refine leads_hasWitness (u := v) site st₁ (count' ▸ inputs.cells) (count' ▸ inputs.rows)
    (by omega) read table (fun none => fail fun wits' rest' found' => ?_)
    (fun some v' v2' v27' v11' => final v' v2' v27' (v11'.trans v11) some) wits.length 0
    (Nat.zero_add _) (fun j lt low => (nomatch low)) _ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [found] at found'
    cases found'
    exact none
  all_goals rv_fact
  rw [count']

end BtcLean.Impl.ISA.RV64.Decode
