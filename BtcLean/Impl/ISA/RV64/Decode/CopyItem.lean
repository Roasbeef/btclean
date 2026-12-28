import BtcLean.Impl.ISA.RV64.Decode.ItemPath

/-!
  # The copy of one witness item

  Checked claims:

  * `leads_copyItem`: the function copies a witness item into the new array, and the slice of
    the item points to the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W L : List (Word × Nat)} {f pc Z P e p d z w : Word} {cost k T off n i c j l : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {b : Word × List UInt8}

/-- The offset of an item in its array. -/
private theorem item_offset : 24#64 * BitVec.ofNat 64 j = BitVec.ofNat 64 (24 * j) :=
  (BitVec.ofNat_mul _ _).symm

set_option maxRecDepth 65536 in
/-- Behind the copy, the slice gets its new address. -/
private theorem leads_itemSlice (site : TxSite G S pool r start ws old)
    (st : CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k z w l L m s bs)
    (parts : [(z, 24), (w, l)].Pairwise Apart ∧
      ∀ q ∈ [(z, 24), (w, l)], Away q (txFrame r :: txRanges r))
    (path : ItemPath G r L Z T P e d n i c m) (less : j < c)
    (item : d + BitVec.ofNat 64 (24 * j) = z) (room : off + l ≤ T) (large : T < 2 ^ 32)
    (own : Owned G.p.readable G.p.writable 8 (z, 24))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 j)
    (u8 : u 8 = BitVec.ofNat 64 off) (u9 : u 9 = BitVec.ofNat 64 (8 * i)) (u10 : u 10 = Z)
    (u11 : u 11 = BitVec.ofNat 64 l) (u12 : u 12 = BitVec.ofNat 64 T)
    (u15 : u 15 = BitVec.ofNat 64 (24 * j))
    (next : ∀ heap v, CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k z w l L heap s bs →
      (∀ q ∈ s.kept ++ L, Same q m heap) → Same (w, l) m heap → Same (r 10, 64) m heap →
      ItemPath G r L Z T P e d n i c heap →
      readLE heap z 8 = (if l = 0 then Z else Z + BitVec.ofNat 64 off) →
      readLE heap (z + 8#64) 8 = BitVec.ofNat 64 l →
      readLE heap (z + 16#64) 8 = BitVec.ofNat 64 l →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 i → v 7 = BitVec.ofNat 64 (j + 1) →
      v 8 = BitVec.ofNat 64 (off + l) → v 9 = BitVec.ofNat 64 (8 * i) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2654#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, all, frame, buffer⟩ := st
  have way := path
  obtain ⟨⟨slot₁, slot₂⟩, index, offset, count, head, link, size, array, lt, few, small,
    shownQ, shownE, inQ, inE⟩ := path
  have rt := site.lib.rt
  have barrier := rt.flag
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyItem.loaded (code .txDecode)
  unfold txFrame txRanges at all parts
  unfold txFrame txRanges txDepth at now
  unfold txRanges txDepth at ready
  simp only [List.cons_append, List.nil_append] at now all
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have hold := all.pool
  have far := Pool.away_inside hold (q := (P + BitVec.ofNat 64 (8 * i), 8)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inQ q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_right _ one), two⟩
  have farE := Pool.away_inside hold (q := (e + 64#64, 24)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inE q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_right _ one), two⟩
  have far₁ := parts.2 _ (.head _)
  have far₂ := parts.2 _ (.tail _ (.head _))
  have apart := (List.pairwise_cons.mp parts.1).1 _ (.head _)
  have total : BitVec.ofNat 64 off + BitVec.ofNat 64 l = BitVec.ofNat 64 (off + l) :=
    (BitVec.ofNat_add _ _).symm
  go_rest 480
  go_run
  rw [ite_eq_right (by rw [total]; simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run 180
  rw [mask_length (by omega), total, BitVec.add_comm _ d, item]
  generalize new : (if l = 0 then (0#64 : Word) else BitVec.ofNat 64 off) + Z = y at *
  go_run
  go_meet_keep hold 0x2aec30 [5 ↦ r 10, 6 ↦ BitVec.ofNat 64 i, 7 ↦ BitVec.ofNat 64 j, 8 ↦ y,
    9 ↦ BitVec.ofNat 64 (8 * i), 10 ↦ Z, 12 ↦ BitVec.ofNat 64 T, 13 ↦ BitVec.ofNat 64 (off + l),
    15 ↦ z] with v heap
  replace all := all.keep hold bytes (by region)
  replace hold := all.pool
  go_run 6
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace all := all.keep hold same (by region)
  have kept := same_next (K := s.kept) (W := L)
    (fun q mem => bytes q (List.mem_append_right _ mem)) same fun _ => id
  refine next _ _ ⟨now, all, whole.same code jumps (by region) (by region) (by region),
    buffer.same (by region)⟩ kept (by region) (by region)
    (way.same (fun q mem => kept q (List.mem_append_right _ mem)) (by region) ⟨?_, ?_⟩ ?_ ?_)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left 5
  all_goals try rv_fact
  · exact (BitVec.ofNat_add _ _).symm
  refine Eq.trans (b := y) (by rv_fact) ?_
  rw [← new]
  split
  · exact BitVec.zero_add _
  · exact BitVec.add_comm _ _

set_option maxRecDepth 65536 in
/-- The function copies the bytes. An empty item has no bytes to copy. -/
private theorem leads_itemBytes (site : TxSite G S pool r start ws old) {xs : List UInt8}
    (st : CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k z w l L m s bs)
    (parts : [(z, 24), (w, l)].Pairwise Apart ∧
      ∀ q ∈ [(z, 24), (w, l)], Away q (txFrame r :: txRanges r))
    (path : ItemPath G r L Z T P e d n i c m) (less : j < c)
    (item : d + BitVec.ofNat 64 (24 * j) = z) (room : off + l ≤ T) (large : T < 2 ^ 32)
    (own : Owned G.p.readable G.p.writable 8 (z, 24))
    (text : Symbolic.Bytes m p xs) (size' : xs.length = l)
    (inside : Inside [(p, l)] s.kept) (shown : Shown G.p.readable 1 (p, l))
    (ownW : Owned G.p.readable G.p.writable 1 (w, l))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 j)
    (u8 : u 8 = BitVec.ofNat 64 off) (u9 : u 9 = BitVec.ofNat 64 (8 * i)) (u10 : u 10 = Z)
    (u11 : u 11 = BitVec.ofNat 64 l) (u12 : u 12 = BitVec.ofNat 64 T) (u13 : u 13 = p)
    (u15 : u 15 = BitVec.ofNat 64 (24 * j)) (u16 : u 16 = w) (u17 : u 17 = BitVec.ofNat 64 l)
    (next : ∀ heap v, CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k z w l L heap s bs →
      (∀ q ∈ s.kept ++ L, Same q m heap) → Symbolic.Bytes heap w xs → Same (r 10, 64) m heap →
      ItemPath G r L Z T P e d n i c heap →
      readLE heap z 8 = (if l = 0 then Z else Z + BitVec.ofNat 64 off) →
      readLE heap (z + 8#64) 8 = BitVec.ofNat 64 l →
      readLE heap (z + 16#64) 8 = BitVec.ofNat 64 l →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 i → v 7 = BitVec.ofNat 64 (j + 1) →
      v 8 = BitVec.ofNat 64 (off + l) → v 9 = BitVec.ofNat 64 (8 * i) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2612#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have st₂ := st
  obtain ⟨now, all, frame, buffer⟩ := st
  have way := path
  obtain ⟨⟨slot₁, slot₂⟩, index, offset, count, head, link, size, array, lt, few, small,
    shownQ, shownE, inQ, inE⟩ := path
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyItem.loaded (code .txDecode)
  have parts' := parts
  unfold txFrame txRanges at all parts'
  unfold txFrame txRanges txDepth at now
  unfold txRanges txDepth at ready
  simp only [List.cons_append, List.nil_append] at now all
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have hold := all.pool
  have far₁ := parts'.2 _ (.head _)
  have far₂ := parts'.2 _ (.tail _ (.head _))
  have apart := (List.pairwise_cons.mp parts'.1).1 _ (.head _)
  have farS := Pool.away_inside hold (q := (p, l)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inside q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_left _ one), two⟩
  go_rest 480
  go_run
  refine leads_branch (fun equal => ?_) fun other => ?_
  · have empty : l = 0 := by
      by_contra full
      exact farS (w, l) (by simp) p (by unfold Hits; simp; omega)
        (by rw [← equal]; unfold Hits; simp; omega)
    refine leads_itemSlice (Z := Z) site st₂ parts way less item room large own ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_
      ?_ ?_ ?_
    rotate_right
    · intro heap' v' st' kept same₁ tx' way' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v8 v9 v10 v12
      exact next heap' v' st' kept
        (fun i lt => absurd (Nat.lt_of_lt_of_eq lt (size'.trans empty)) (Nat.not_lt_zero i))
        tx' way' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v8 v9 v10 v12
    all_goals rv_fact
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace all := all.keep hold same₁ (by region)
  have saved := same_next (K := s.kept) (W := L) (fun _ _ _ _ => rfl) same₁ fun _ => id
  have text' := Symbolic.Bytes.same text size'
    (same_inside inside fun u mem => saved u (List.mem_append_left _ mem))
  have held := Pool.held_inside hold (q := (p, l)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inside q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_left _ one), two⟩
  go_keep hold leads_memmove rt (n := l) with q₁ heap₁ copy
  replace all := all.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => id
  have first : Same (r 10, 64) m heap₁ := by region
  replace text' : Symbolic.Bytes heap₁ w xs := Symbolic.Bytes.copy text' size'.le copy
  go_run 126
  refine leads_itemSlice (Z := Z) site ⟨now, all, whole.same code jumps (by region) (by region)
    (by region), buffer.same (by region)⟩ parts (way.same (fun q mem => saved q
      (List.mem_append_right _ mem)) first ⟨?_, ?_⟩ ?_ ?_) less item room large own ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_
      ?_ ?_ ?_ ?_
  rotate_right
  · intro heap' v' st' kept same₂ tx' way' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v8 v9 v10 v12
    refine next heap' v' st' (fun u mem x hit => (kept u mem x hit).trans (saved u mem x hit))
      ?_ ?_ way' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v8 v9 v10 v12
    · exact Symbolic.Bytes.same text' size' same₂
    · exact fun x hit => (tx' x hit).trans (first x hit)
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function copies one witness item. -/
theorem leads_copyItem (site : TxSite G S pool r start ws old)
    (st : CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) m s bs)
    (cell : Staged G W s.kept m b p) (room : off + b.2.length ≤ T) (large : T < 2 ^ 32)
    (array : Owned G.p.readable G.p.writable 1 (Z, T))
    (path : ItemPath G r W Z T P e d n i c m) (less : j < c)
    (item : d + BitVec.ofNat 64 (24 * j) = b.1)
    (farQ : Apart (P + BitVec.ofNat 64 (8 * i), 8) (b.1, 24))
    (farE : Apart (e + 64#64, 24) (b.1, 24))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 j)
    (u8 : u 8 = BitVec.ofNat 64 off) (u9 : u 9 = BitVec.ofNat 64 (8 * i)) (u10 : u 10 = Z)
    (u12 : u 12 = BitVec.ofNat 64 T)
    (next : ∀ heap v, CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) heap s bs →
      CopyStep W s.kept Z off b m heap → Same (r 10, 64) m heap →
      ItemPath G r W Z T P e d n i c heap →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 i → v 7 = BitVec.ofNat 64 (j + 1) →
      v 8 = BitVec.ofNat 64 (off + b.2.length) → v 9 = BitVec.ofNat 64 (8 * i) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨z, xs⟩ := b
  dsimp only at *
  obtain ⟨w, place⟩ : ∃ w, w = (if off = T then (0#64 : Word) else BitVec.ofNat 64 off) + Z :=
    ⟨_, rfl⟩
  have place' : xs.length ≠ 0 → w = Z + BitVec.ofNat 64 off := fun full => by
    rw [place, ite_eq_right (by omega), BitVec.add_comm]
  have pairs := st.pairs
  obtain ⟨D, N, o, mem, fit, small', addr⟩ := cell.part
  dsimp only at addr
  have part : Inside [(z, 24)] W := fun q one x hit => by
    obtain rfl := List.mem_singleton.mp one
    rw [addr] at hit
    exact ⟨_, mem, RV64.Chain.part_slice fit x hit⟩
  obtain ⟨L, pairs', sub, over⟩ := exists_cell place' pairs mem fit small' room (by omega)
  rw [← addr] at pairs' sub over
  obtain ⟨st₁, parts⟩ := (st.over sub pairs').cut
  have way := path.over (path.inQ.others place' pairs over room farQ)
    (path.inE.others place' pairs over room farE)
  have final heap (same : ∀ q ∈ s.kept ++ L, Same q m heap) (moved : Moved heap Z off
      (z, xs)) : CopyStep W s.kept Z off (z, xs) m heap :=
    .of_cut place' pairs part over room (by omega)
      (fun q mem => same q (List.mem_append_right _ mem))
      (fun q mem => same q (List.mem_append_left _ mem)) moved
  have finish heap (st : CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k z w xs.length L heap s bs) :
      CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) heap s bs :=
    (st.back parts).over over pairs
  obtain ⟨-, own₁, ptr₁, len₁, text, inside, shown⟩ := cell
  dsimp only at own₁ ptr₁ len₁ text inside shown
  have shownW : Owned G.p.readable G.p.writable 1 (w, xs.length) :=
    place_owned place' room array
  have st₂ := st₁
  have way₂ := way
  obtain ⟨now, all, frame, buffer⟩ := st₁
  generalize size' : xs.length = l at *
  obtain ⟨⟨slot₁, slot₂⟩, index, offset, count, head, link, size, items, lt, few, small,
    shownQ, shownE, inQ, inE⟩ := way
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyItem.loaded (code .txDecode)
  have parts' := parts
  unfold txFrame txRanges at all parts'
  unfold txFrame txRanges txDepth at now
  unfold txRanges txDepth at ready
  simp only [List.cons_append, List.nil_append] at now all
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have hold := all.pool
  have far := Pool.away_inside hold (q := (P + BitVec.ofNat 64 (8 * i), 8)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inQ q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_right _ one), two⟩
  have far₀ := Pool.away_inside hold (q := (e + 64#64, 24)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inE q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_right _ one), two⟩
  have far₁ := parts'.2 _ (.head _)
  have far₂ := parts'.2 _ (.tail _ (.head _))
  have apart := (List.pairwise_cons.mp parts'.1).1 _ (.head _)
  have times : 24#64 * BitVec.ofNat 64 j = BitVec.ofNat 64 (24 * j) := item_offset
  have last : ∀ heap v, CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k z w l L heap s bs →
      (∀ q ∈ s.kept ++ L, Same q m heap) → Symbolic.Bytes heap w xs → Same (r 10, 64) m heap →
      ItemPath G r L Z T P e d n i c heap →
      readLE heap z 8 = (if l = 0 then Z else Z + BitVec.ofNat 64 off) →
      readLE heap (z + 8#64) 8 = BitVec.ofNat 64 l →
      readLE heap (z + 16#64) 8 = BitVec.ofNat 64 l →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 i → v 7 = BitVec.ofNat 64 (j + 1) →
      v 8 = BitVec.ofNat 64 (off + l) → v 9 = BitVec.ofNat 64 (8 * i) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2534#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
    intro heap v st kept text tx way ptr len cap
    refine next heap v (finish heap st) (final heap kept ⟨?_, ?_, ?_, ?_⟩) tx
      (way.over path.inQ path.inE)
    · dsimp only
      rw [size']
      exact ptr
    · dsimp only
      rw [size']
      exact len
    · dsimp only
      rw [size']
      exact cap
    · intro i lt
      dsimp only at lt
      rw [← place' (by omega)]
      exact text i lt
  have main v := leads_itemBytes (u := v) (pc := pc) (cost := cost) (out := out) site st₂ parts
    way₂ less item room large own₁ text size' inside shown shownW
  go_rest 480
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  rw [times, item]
  go_run
  rw [mask_offset (by omega) (by omega), ← place, word_sub (by omega) (by omega),
    toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun low => ?_) fun high => ?_
  · obtain rfl : l = T - off := by omega
    go_run 84
    refine main _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ last
    all_goals rv_fact
  · go_run 84
    refine main _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ last
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
