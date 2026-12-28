import BtcLean.Impl.ISA.RV64.Decode.CopyInput

/-!
  # The copy of one output script

  Checked claims:

  * `leads_copyOutput`: the function copies an output script into the new array, and the slice
    of the script points to the copy.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r pool : Nat → Word} {start m₀ m : Memory}
  {ws old W L : List (Word × Nat)} {f pc Z O b p w : Word} {cost k T off n i l : Nat}
  {out : (Nat → Word) → Memory → Prop} {s : Arena} {bs : List UInt8} {u : Nat → Word}
  {c : Word × List UInt8}

set_option maxRecDepth 65536 in
/-- Behind the copy, the slice gets its new address. -/
private theorem leads_outputSlice (site : TxSite G S pool r start ws old)
    (st : CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k (b + 8#64) w l L m s bs)
    (parts : [(b + 8#64, 24), (w, l)].Pairwise Apart ∧
      ∀ q ∈ [(b + 8#64, 24), (w, l)], Away q (txFrame r :: txRanges r))
    (room : off + l ≤ T) (small : T < 2 ^ 32) (slots : CopySlots r Z T m)
    (count : readLE m (r 10 + 40#64) 8 = BitVec.ofNat 64 n)
    (head : readLE m (r 10 + 32#64) 8 = O) (lt : i < n) (few : n < 2 ^ 32)
    (linkQ : readLE m (O + BitVec.ofNat 64 (8 * i)) 8 = b)
    (shownQ : Shown G.p.readable 8 (O + BitVec.ofNat 64 (8 * i), 8))
    (own : Owned G.p.readable G.p.writable 8 (b + 8#64, 24))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 off)
    (u9 : u 9 = BitVec.ofNat 64 (8 * i)) (u10 : u 10 = Z) (u11 : u 11 = BitVec.ofNat 64 l)
    (u12 : u 12 = BitVec.ofNat 64 T)
    (next : ∀ heap v, CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k (b + 8#64) w l L heap s bs →
      (∀ q ∈ s.kept ++ L, Same q m heap) → Same (w, l) m heap → Same (r 10, 64) m heap →
      CopySlots r Z T heap →
      readLE heap (b + 8#64) 8 = (if l = 0 then Z else Z + BitVec.ofNat 64 off) →
      readLE heap (b + 16#64) 8 = BitVec.ofNat 64 l →
      readLE heap (b + 24#64) 8 = BitVec.ofNat 64 l →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 (i + 1) → v 7 = BitVec.ofNat 64 (off + l) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2856#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨now, all, frame, buffer⟩ := st
  obtain ⟨slot₁, slot₂⟩ := slots
  have rt := site.lib.rt
  have barrier := rt.flag
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyOutput.loaded (code .txDecode)
  unfold txFrame txRanges at all parts
  unfold txFrame txRanges txDepth at now
  unfold txRanges txDepth at ready
  simp only [List.cons_append, List.nil_append] at now all
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have hold := all.pool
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
  go_run 146
  rw [mask_length (by omega), total, BitVec.add_comm _ O]
  generalize new : (if l = 0 then (0#64 : Word) else BitVec.ofNat 64 off) + Z = y at *
  go_run
  go_meet_keep hold 0x2aed0e [5 ↦ r 10, 6 ↦ BitVec.ofNat 64 i, 7 ↦ y,
    8 ↦ BitVec.ofNat 64 (off + l), 9 ↦ b, 10 ↦ Z, 12 ↦ BitVec.ofNat 64 T] with v heap
  replace all := all.keep hold bytes (by region)
  replace hold := all.pool
  go_run 14
  refine leads_hold hold now (by region) (by region) fun hold now same => ?_
  replace all := all.keep hold same (by region)
  have kept := same_next (K := s.kept) (W := L)
    (fun q mem => bytes q (List.mem_append_right _ mem)) same fun _ => id
  refine next _ _ ⟨now, all, whole.same code jumps (by region) (by region) (by region),
    buffer.same (by region)⟩ kept (by region) (by region) ⟨?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  rotate_left 3
  all_goals try rv_fact
  rotate_left 1
  · refine Eq.trans (b := y) (by rv_fact) ?_
    rw [← new]
    split
    · exact BitVec.zero_add _
    · exact BitVec.add_comm _ _
  · exact (BitVec.ofNat_add _ _).symm

set_option maxRecDepth 65536 in
/-- The function copies the bytes. An empty script has no bytes to copy. -/
private theorem leads_outputBytes (site : TxSite G S pool r start ws old) {xs : List UInt8}
    (st : CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k (b + 8#64) w l L m s bs)
    (parts : [(b + 8#64, 24), (w, l)].Pairwise Apart ∧
      ∀ q ∈ [(b + 8#64, 24), (w, l)], Away q (txFrame r :: txRanges r))
    (room : off + l ≤ T) (small : T < 2 ^ 32) (slots : CopySlots r Z T m)
    (count : readLE m (r 10 + 40#64) 8 = BitVec.ofNat 64 n)
    (head : readLE m (r 10 + 32#64) 8 = O) (lt : i < n) (few : n < 2 ^ 32)
    (linkQ : readLE m (O + BitVec.ofNat 64 (8 * i)) 8 = b)
    (inQ : Inside [(O + BitVec.ofNat 64 (8 * i), 8)] L)
    (shownQ : Shown G.p.readable 8 (O + BitVec.ofNat 64 (8 * i), 8))
    (own : Owned G.p.readable G.p.writable 8 (b + 8#64, 24))
    (text : Symbolic.Bytes m p xs) (size : xs.length = l)
    (inside : Inside [(p, l)] s.kept) (shown : Shown G.p.readable 1 (p, l))
    (ownW : Owned G.p.readable G.p.writable 1 (w, l))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 off) (u8 : u 8 = p)
    (u9 : u 9 = BitVec.ofNat 64 (8 * i)) (u10 : u 10 = Z) (u11 : u 11 = BitVec.ofNat 64 l)
    (u12 : u 12 = BitVec.ofNat 64 T) (u13 : u 13 = w) (u14 : u 14 = BitVec.ofNat 64 l)
    (next : ∀ heap v, CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k (b + 8#64) w l L heap s bs →
      (∀ q ∈ s.kept ++ L, Same q m heap) → Symbolic.Bytes heap w xs → Same (r 10, 64) m heap →
      CopySlots r Z T heap →
      readLE heap (b + 8#64) 8 = (if l = 0 then Z else Z + BitVec.ofNat 64 off) →
      readLE heap (b + 16#64) 8 = BitVec.ofNat 64 l →
      readLE heap (b + 24#64) 8 = BitVec.ofNat 64 l →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 (i + 1) → v 7 = BitVec.ofNat 64 (off + l) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2820#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  have st₂ := st
  have slots₂ := slots
  obtain ⟨now, all, frame, buffer⟩ := st
  obtain ⟨slot₁, slot₂⟩ := slots
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyOutput.loaded (code .txDecode)
  have parts' := parts
  unfold txFrame txRanges at all parts'
  unfold txFrame txRanges txDepth at now
  unfold txRanges txDepth at ready
  simp only [List.cons_append, List.nil_append] at now all
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have hold := all.pool
  have farS := Pool.away_inside hold (q := (p, l)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inside q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_left _ one), two⟩
  have far₁ := parts'.2 _ (.head _)
  have far₂ := parts'.2 _ (.tail _ (.head _))
  have apart := (List.pairwise_cons.mp parts'.1).1 _ (.head _)
  go_rest 480
  go_run
  refine leads_branch (fun equal => ?_) fun other => ?_
  · have empty : l = 0 := by
      by_contra full
      exact farS (w, l) (by simp) p (by unfold Hits; simp; omega)
        (by rw [equal]; unfold Hits; simp; omega)
    refine leads_outputSlice (Z := Z) site st₂ parts room small slots₂ count head lt few linkQ
      shownQ own ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    rotate_right
    · intro heap' v' st' kept same₁ tx' slots' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v10 v12
      exact next heap' v' st' kept
        (fun i lt => absurd (Nat.lt_of_lt_of_eq lt (size.trans empty)) (Nat.not_lt_zero i))
        tx' slots' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v10 v12
    all_goals rv_fact
  go_run
  refine leads_hold hold now (by region) (by region) fun hold now same₁ => ?_
  replace all := all.keep hold same₁ (by region)
  have saved := same_next (K := s.kept) (W := L) (fun _ _ _ _ => rfl) same₁ fun _ => id
  have text' := Symbolic.Bytes.same text size
    (same_inside inside fun u mem => saved u (List.mem_append_left _ mem))
  have held := Pool.held_inside hold (q := (p, l)) fun q mem x hit =>
    let ⟨u, one, two⟩ := inside q mem x hit
    ⟨u, List.mem_append_right _ (List.mem_append_left _ one), two⟩
  go_keep hold leads_memmove rt (n := l) with q₁ heap₁ copy
  replace all := all.keep hold bytes (by region)
  replace saved := same_next saved bytes fun _ => id
  have first : Same (r 10, 64) m heap₁ := by region
  replace text' : Symbolic.Bytes heap₁ w xs := Symbolic.Bytes.copy text' size.le copy
  have keepQ := same_inside inQ fun u mem => saved u (List.mem_append_right _ mem)
  go_run 112
  refine leads_outputSlice (Z := Z) site ⟨now, all, whole.same code jumps (by region) (by region)
    (by region), buffer.same (by region)⟩ parts room small ⟨?_, ?_⟩ ?_ ?_ lt few
    ((keepQ.read (by region)).trans linkQ) shownQ own ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  rotate_right
  · intro heap' v' st' kept same₂ tx' slots' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v10 v12
    refine next heap' v' st' (fun u mem x hit => (kept u mem x hit).trans (saved u mem x hit))
      ?_ ?_ slots' ptr₁ len₁ cap₁ v2 v27 v5 v6 v7 v10 v12
    · exact Symbolic.Bytes.same text' size same₂
    · exact fun x hit => (tx' x hit).trans (first x hit)
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The function copies one output script. -/
theorem leads_copyOutput (site : TxSite G S pool r start ws old)
    (st : CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) m s bs)
    (cell : Staged G W s.kept m c p) (room : off + c.2.length ≤ T) (small : T < 2 ^ 32)
    (array : Owned G.p.readable G.p.writable 1 (Z, T)) (slots : CopySlots r Z T m)
    (count : readLE m (r 10 + 40#64) 8 = BitVec.ofNat 64 n)
    (head : readLE m (r 10 + 32#64) 8 = O) (lt : i < n) (few : n < 2 ^ 32)
    (linkQ : readLE m (O + BitVec.ofNat 64 (8 * i)) 8 = b) (at_ : b + 8#64 = c.1)
    (cellO : Shown G.p.readable 8 (O + BitVec.ofNat 64 (8 * i), 8))
    (shownB : Shown G.p.readable 8 (b, 32)) (inO : Inside [(O + BitVec.ofNat 64 (8 * i), 8)] W)
    (farO : Apart (O + BitVec.ofNat 64 (8 * i), 8) (c.1, 24))
    (u2 : u 2 = r 2 + 18446744073709551136#64) (u27 : u 27 = G.thread) (u5 : u 5 = r 10)
    (u6 : u 6 = BitVec.ofNat 64 i) (u7 : u 7 = BitVec.ofNat 64 off) (u10 : u 10 = Z)
    (u12 : u 12 = BitVec.ofNat 64 T)
    (next : ∀ heap v, CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) heap s bs →
      CopyStep W s.kept Z off c m heap → Same (r 10, 64) m heap → CopySlots r Z T heap →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 (i + 1) → v 7 = BitVec.ofNat 64 (off + c.2.length) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out)) :
    Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, u, m⟩
      (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
  obtain ⟨z, xs⟩ := c
  dsimp only at *
  subst at_
  obtain ⟨w, place⟩ : ∃ w, w = (if off = T then (0#64 : Word) else BitVec.ofNat 64 off) + Z :=
    ⟨_, rfl⟩
  have place' : xs.length ≠ 0 → w = Z + BitVec.ofNat 64 off := fun full => by
    rw [place, ite_eq_right (by omega), BitVec.add_comm]
  have pairs := st.pairs
  obtain ⟨d, N, o, mem, fit, small', addr⟩ := cell.part
  dsimp only at addr
  have part : Inside [(b + 8#64, 24)] W := fun q one x hit => by
    obtain rfl := List.mem_singleton.mp one
    rw [addr] at hit
    exact ⟨_, mem, RV64.Chain.part_slice fit x hit⟩
  obtain ⟨L, pairs', sub, over⟩ := exists_cell place' pairs mem fit small' room (by omega)
  rw [← addr] at pairs' sub over
  obtain ⟨st₁, parts⟩ := (st.over sub pairs').cut
  have insideQ := inO.others place' pairs over room farO
  have final heap (same : ∀ q ∈ s.kept ++ L, Same q m heap) (moved : Moved heap Z off
      (b + 8#64, xs)) : CopyStep W s.kept Z off (b + 8#64, xs) m heap :=
    .of_cut place' pairs part over room (by omega)
      (fun q mem => same q (List.mem_append_right _ mem))
      (fun q mem => same q (List.mem_append_left _ mem)) moved
  have finish heap (st : CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k (b + 8#64) w xs.length L heap s bs) :
      CopyAt G S r ⟨r 2, ws, cost, m₀⟩ f k ((Z, T) :: W) heap s bs :=
    (st.back parts).over over pairs
  obtain ⟨-, own₁, ptr₁, len₁, text, inside, shown⟩ := cell
  dsimp only at own₁ ptr₁ len₁ text inside shown
  have shownW : Owned G.p.readable G.p.writable 1 (w, xs.length) :=
    place_owned place' room array
  have st₂ := st₁
  have slots₂ := slots
  obtain ⟨now, all, frame, buffer⟩ := st₁
  generalize size : xs.length = l at *
  obtain ⟨slot₁, slot₂⟩ := slots
  have rt := site.lib.rt
  have ready := site.ready
  have whole := frame
  obtain ⟨code, jumps, back, flag, tx, table, self, enc, buf, len, cap, arena⟩ := frame
  have near := txCopyOutput.loaded (code .txDecode)
  have parts' := parts
  unfold txFrame txRanges at all parts'
  unfold txFrame txRanges txDepth at now
  unfold txRanges txDepth at ready
  simp only [List.cons_append, List.nil_append] at now all
  have own₂ := site.args.spill
  have own₃ := site.args.tx
  have shift : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have last : ∀ heap v, CutAt G S r ⟨r 2, ws, cost, m₀⟩ f k (b + 8#64) w l L heap s bs →
      (∀ q ∈ s.kept ++ L, Same q m heap) → Symbolic.Bytes heap w xs → Same (r 10, 64) m heap →
      CopySlots r Z T heap →
      readLE heap (b + 8#64) 8 = (if l = 0 then Z else Z + BitVec.ofNat 64 off) →
      readLE heap (b + 16#64) 8 = BitVec.ofNat 64 l →
      readLE heap (b + 24#64) 8 = BitVec.ofNat 64 l →
      v 2 = r 2 + 18446744073709551136#64 → v 27 = G.thread → v 5 = r 10 →
      v 6 = BitVec.ofNat 64 (i + 1) → v 7 = BitVec.ofNat 64 (off + l) → v 10 = Z →
      v 12 = BitVec.ofNat 64 T →
      Leads G.p G.lib ⟨btcdRV64TxDecodeBase + 2758#64, v, heap⟩
        (Returned G ⟨pc, r, m₀⟩ ws cost out) := by
    intro heap v st kept text tx slots ptr len cap
    refine next heap v (finish heap st) (final heap kept ⟨?_, ?_, ?_, ?_⟩) tx slots
    · dsimp only
      rw [size]
      exact ptr
    · dsimp only
      rw [size, BitVec.add_assoc]
      exact len
    · dsimp only
      rw [size, BitVec.add_assoc]
      exact cap
    · intro i lt
      dsimp only at lt
      rw [← place' (by omega)]
      exact text i lt
  have main v := leads_outputBytes (u := v) (pc := pc) (cost := cost) (out := out) site st₂ parts
    room small slots₂ count head lt few linkQ insideQ cellO own₁ text size inside shown shownW
  go_rest 480
  go_run
  rw [ite_eq_right (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
  go_run 30
  rw [shift]
  go_run
  rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
  go_run
  rw [mask_offset (by omega) (by omega), ← place, word_sub (by omega) (by omega),
    toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun low => ?_) fun high => ?_
  · obtain rfl : l = T - off := by omega
    go_run 76
    refine main _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ last
    all_goals rv_fact
  · go_run 76
    refine main _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ last
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Decode
