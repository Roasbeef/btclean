import BtcLean.Impl.ISA.RV64.Parse.RowSpot

/-!
  # A larger block for a vector that a reader fills on RV64

  Checked claims:
  * `RowBlock.granted`: a new block of the allocator is a block for records.
  * `RowsLoop.grow`: the facts of the loop hold for the new block after the
    records have moved, the old block was returned and the header was set.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h d e : Word}
  {size low deep n k w c u cap big : Nat} {bs rest : List UInt8}
  {m heap m1 m2 m3 out : Memory} {S T gone : List (Word × Nat)}
  {r : Nat → Word} {α : Type} [Codec α] {L : RowLayout α} {xs : List α}

/-- The request may use more of the stack. -/
theorem grant_parts (g : H.Grant S heap m1 n e) (inside : ∀ q ∈ S, ∃ t ∈ T, Part q t) :
    H.Grant T heap m1 n e :=
  { g with kept := fun x own gap => (g.keeps.parts inside x own gap).1 }

/-- A new block of the allocator. -/
theorem RowBlock.granted (half : ∀ x, p.writable x → x.toNat + 1 < 2 ^ 63)
    (since : Since H [] S c m heap) (grant : H.Grant T heap m1 n e) (pos : 0 < n) :
    RowBlock H m e n m1 := by
  have use (i : Nat) (lt : i < n) := H.usable heap _ (grant.fresh i lt)
  have fits := grant.fits
  have aligned := grant.aligned
  refine ⟨⟨⟨by simp only; omega, fits.le, fun i lt => (use i lt).1⟩, fits.le,
    fun i lt => (use i lt).2⟩, grant.owned, (unused_grant grant).since since, ?_,
    .inr ⟨pos, grant.live, grant.nonzero⟩⟩
  have := half _ (use (n - 1) (by omega)).2
  rw [Tokenizer.word, BitVec.toNat_add, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- The block stays in use when another one is returned. -/
theorem RowBlock.freed (h : RowBlock H m e n heap) (step : Since H gone S c heap out)
    (gap : ∀ q ∈ gone, Apart q (e, n) ∧ e ≠ q.1) (pos : 0 < n) : RowBlock H m e n out := by
  refine { h with
    taken := fun i lt => step.used _ (h.taken i lt) (outside_iff.mpr fun q mem hit =>
      (gap q mem).1 _ hit (hits_offset lt))
    live := .inr ?_ }
  rcases h.live with ⟨none, _⟩ | ⟨_, live, nonzero⟩
  · omega
  · exact ⟨pos, step.blocks e n pos nonzero live fun q mem => (gap q mem).2, nonzero⟩

/-- The vector gets a block for `big` records. The steps are the request, the
move of the records, the return of the old block, if there was one, and the
stores to the header. -/
theorem RowsLoop.grow (s : RowsLoop p lib H cell kind v L r m a b h size low deep w n bs d cap c
      xs k rest heap) (site : ReaderSite p r a b h size deep 24)
    (owns : ReaderOwns H r a b h size deep 24 m) (fit : low + 120 = deep) (small : deep < 2 ^ 63)
    (room : xs.length ≤ cap) (more : cap ≤ big)
    (pos : 0 < L.step * big) (env : ParseHost p lib H cell kind v out)
    (grant : H.Grant [(r 2 - BitVec.ofNat 64 deep, low)] heap m1 (L.step * big) e)
    (shift : Changes [(e, L.step * big), (d, L.step * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved L.live L.step m1 m2 (e + BitVec.ofNat 64 (L.step * i))
      (d + BitVec.ofNat 64 (L.step * i)))
    (old : ∀ q ∈ gone, q = (d, L.step * cap) ∧ 0 < L.step * cap)
    (freed : Since H gone [(r 2 - BitVec.ofNat 64 deep, low)] 0 m2 m3)
    (stored : Changes [(h, 24)] m3 out) (first : readLE out h 8 = e)
    (last : readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (L.step * xs.length))
    (stop : readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (L.step * big)) :
    RowsLoop p lib H cell kind v L r m a b h size low deep w n bs e big
      (c + units (L.step * big)) xs k rest out := by
  have ⟨_, frame, feed, pair, since, block, _, _, _, rows, progress⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have upper : r 2 - 120#64 = r 2 - BitVec.ofNat 64 deep + BitVec.ofNat 64 low := by
    subst fit
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 low = y
    bv_omega
  have lower : Part (r 2 - BitVec.ofNat 64 deep, low) (r 2 - BitVec.ofNat 64 deep, deep) := by
    simpa using part_slice (a := r 2 - BitVec.ofNat 64 deep) (n := deep) (o := 0) (k := low)
      (by omega)
  have top : Part (r 2 - 120#64, 120) (r 2 - BitVec.ofNat 64 deep, deep) := by
    rw [upper]
    exact part_slice (by omega)
  have halves : Apart (r 2 - BitVec.ofNat 64 deep, low) (r 2 - 120#64, 120) := by
    have := (slice_apart (a := r 2 - BitVec.ofNat 64 deep) (o := 0) (k := low) (q := low) (j := 120)
      (by omega) (by omega)).symm
    rw [upper]
    simpa using this
  have new := unused_grant grant
  have own {q : Word × Nat} (q_own : H.Owned m q.1 q.2) : H.Owned heap q.1 q.2 := since.owned q_own
  have asked := Since.grant grant
  have shifted := Since.changes (H := H) shift
    (by simpa using ⟨grant.owned, asked.owned block.taken⟩)
  have shifted_taken := shifted.owned grant.owned
  have grown : Since H [] [(r 2 - BitVec.ofNat 64 deep, low), (d, L.step * cap)] _ heap m2 :=
    (asked.parts (by simp [Part.refl])).trans shifted (by simp)
      (by simpa using ⟨.inr new, .inl (.inr .refl)⟩)
  have whole := since.trans grown (by simp)
    (by simpa using ⟨.inl (.inr (.inr lower)), .inr block.fresh⟩)
  have whole := whole.trans freed (fun q mem => by
    obtain ⟨rfl, some⟩ := old q mem
    exact ⟨some, block.fresh⟩) (by simpa using .inl (.inr (.inr lower)))
  have header := Since.changes stored (by simpa using whole.owned owns.object)
  have whole := whole.trans header (by simp) (by simpa using .inl (.inr (.inl .refl)))
  have after : H.Keeps [(d, L.step * cap), (r 2 - BitVec.ofNat 64 deep, low), (h, 24)] m2 out := by
    refine Heap.Keeps.trans (freed.keeps.mono fun q mem => ?_) (header.keeps.mono (by simp))
    rcases List.mem_append.mp mem with mem | mem
    · simp [(old q mem).1]
    · simp_all
  have keeps := (grown.keeps.mono (by simp)).trans after
  have offOld {x : Word} {j : Nat} (mine : H.Owned m x j) : Apart (d, L.step * cap) (x, j) :=
    block.apart mine
  have copy {x : Word} {j : Nat} (mine : H.Owned m x j)
      (one : Apart (r 2 - BitVec.ofNat 64 deep, low) (x, j)) (two : Apart (h, 24) (x, j)) :
      Copy heap out x x j ∧ H.Owned out x j :=
    ⟨keeps_copy keeps (own (q := (x, j)) mine) (by simpa using ⟨offOld mine, one, two⟩),
      whole.owned mine⟩
  have stream := copy owns.stream (one.mono lower) five
  have data := copy owns.bytes (two.mono lower) six
  have saved := copy (taken_part owns.stack top) halves (three.mono top).symm
  have argument := copy owns.pair (four.mono lower) seven
  have fresh := (((RowBlock.granted env.low since grant pos).since shifted).freed freed (by
    intro q mem
    obtain ⟨rfl, some⟩ := old q mem
    have gap := new.apart block.taken
    exact ⟨gap.symm, fun same =>
      gap e (by simpa [Hits] using pos) (by simpa [Hits, same] using some)⟩)
    pos).since header
  refine ⟨env, frame.copied saved.1, feed.copied stream.1 data.1 stream.2 data.2, ?_,
    by simpa using whole, fresh, first, last, stop, ?_, progress⟩
  · have ⟨shown, _, target⟩ := pair
    have copied := argument.1
    exact ⟨shown, argument.2, by rv_fact⟩
  · have inside (i : Nat) (lt : i < xs.length) :
        Part (d + BitVec.ofNat 64 (L.step * i), L.step) (d, L.step * cap) ∧
        Part (e + BitVec.ofNat 64 (L.step * i), L.step) (e, L.step * big) :=
      ⟨part_slice (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)),
        part_slice (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))⟩
    refine ((rows.avoid (set := fun y => Far H m d (L.step * cap) y ∨ Hits (e, L.step * big) y)
      fun y => ?_).move (d := e) (heap := out) (fun i lt => ?_) fun y mine free => ?_).away
      fun y far => ?_
    · exact fun either => either.imp_right (new y)
    · obtain ⟨here, there⟩ := inside i lt
      have first := asked.copy (taken_part block.taken here)
        (by simpa using ((offOld owns.stack).mono here).symm.mono lower)
      have last := keeps_copy after (taken_part shifted_taken there) (by
        simpa using ⟨(new.apart block.taken).symm.mono_right there,
          ((new.apart (own (q := (_, _)) owns.stack)).mono there).symm.mono lower,
          ((new.apart (own (q := (_, _)) owns.object)).mono there).symm⟩)
      exact (Moved.copy last).trans ((moved i lt).trans (Moved.copy first))
    · refine keeps y mine (outside_iff.mpr (by
        simpa using ⟨fun hit => free (.inl (.inr hit)), fun hit => free (.inl (.inl
          (owns.stack.hit (r := (_, _)) (lower y hit)))), fun hit => free (.inl (.inl
          (owns.object.hit (r := (_, _)) hit)))⟩))
    · exact far.imp .inl id

end BtcLean.Impl.ISA.RV64.Parse
