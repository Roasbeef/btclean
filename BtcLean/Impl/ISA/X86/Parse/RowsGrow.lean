import BtcLean.Impl.ISA.RV64.Parse.RowsGrow
import BtcLean.Impl.ISA.X86.Parse.RowSpot

/-!
  # A larger block for a vector that a reader fills on x86-64

  Checked claims:
  * `grant_after`: a request behind stores to the stack is a request at the
    memory before them.
  * `RowsLoop.grow`: the facts of the loop hold for the new block after the
    records have moved, the old block was returned and the header was set.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since keeps_copy part_slice slice_apart taken_part unused_grant)
open BtcLean.Impl.ISA.RV64.Parse (Far Moved RowBlock RowLayout)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h d e : Word}
  {size low deep full n k w c u cap big : Nat} {bs rest : List UInt8}
  {m heap m1 m2 m3 out : Memory} {S T gone : List (Word × Nat)}
  {r : Nat → Word} {α : Type} [Codec α] {L : RowLayout α} {xs : List α}

/-- The spills and the return address in front of a request belong to the ranges
that the request may change. -/
theorem grant_after {n : Nat} (changes : Changes T m heap) (own : ∀ q ∈ T, H.Owned m q.1 q.2)
    (g : H.Grant S heap out n e) (inside : ∀ q ∈ S, ∃ t ∈ T, Part q t) :
    H.Grant T m out n e := by
  obtain ⟨taken, block, room⟩ := Heap.same changes own
  exact ⟨taken ▸ g.fresh, g.aligned, g.nonzero, g.fits, fun x old gap =>
    (g.keeps.parts inside x (taken ▸ old) gap).1.trans (changes x gap),
    fun x old => g.taken x (taken ▸ old), g.live, fun b k live => g.blocks b k (block ▸ live),
    fun k more => g.room k (room ▸ more)⟩

/-- The vector gets a block for `big` records. The steps are the request, the
move of the records, the return of the old block, if there was one, and the
stores to the header. -/
theorem RowsLoop.grow (s : RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs d cap
    c
      xs k rest heap) (site : ReaderSite p r l a b h size deep full 24)
    (owns : ReaderOwns H r a b h size deep full 24 m) (fit : low + 64 = deep)
    (over : low + 72 = full) (small : deep < 2 ^ 63) (room : xs.length ≤ cap) (more : cap ≤ big)
    (pos : 0 < L.step * big) (env : ParseHost p lib H fs kind v out)
    (grant : H.Grant [(r 4 - BitVec.ofNat 64 deep, low)] heap m1 (L.step * big) e)
    (shift : Changes [(e, L.step * big), (d, L.step * cap)] m1 m2)
    (moved : ∀ i < xs.length, Moved L.live L.step m1 m2 (e + BitVec.ofNat 64 (L.step * i))
      (d + BitVec.ofNat 64 (L.step * i)))
    (old : ∀ q ∈ gone, q = (d, L.step * cap) ∧ 0 < L.step * cap)
    (freed : Since H gone [(r 4 - BitVec.ofNat 64 deep, low)] 0 m2 m3)
    (stored : Changes [(h, 24)] m3 out) (first : readLE out h 8 = e)
    (last : readLE out (h + 8#64) 8 = e + BitVec.ofNat 64 (L.step * xs.length))
    (stop : readLE out (h + 16#64) 8 = e + BitVec.ofNat 64 (L.step * big)) :
    RowsLoop p lib H fs kind v l L r m a b h size low deep full w n bs e big
      (c + units (L.step * big)) xs k rest out := by
  have ⟨_, frame, feed, pair, since, block, _, _, _, rows, progress⟩ := s
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have upper : r 4 - 64#64 = r 4 - BitVec.ofNat 64 deep + BitVec.ofNat 64 low := by
    subst fit
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 low = y
    bv_omega
  have lower : Part (r 4 - BitVec.ofNat 64 deep, low) (r 4 - BitVec.ofNat 64 deep, full) := by
    simpa using part_slice (a := r 4 - BitVec.ofNat 64 deep) (n := full) (o := 0) (k := low)
      (by omega)
  have top : Part (r 4 - 64#64, 72) (r 4 - BitVec.ofNat 64 deep, full) := by
    rw [upper]
    exact part_slice (by omega)
  have halves : Apart (r 4 - BitVec.ofNat 64 deep, low) (r 4 - 64#64, 72) := by
    have := (slice_apart (a := r 4 - BitVec.ofNat 64 deep) (o := 0) (k := low) (q := low) (j := 72)
      (by omega) (by omega)).symm
    rw [upper]
    simpa using this
  have new := unused_grant grant
  have own {q : Word × Nat} (q_own : H.Owned m q.1 q.2) : H.Owned heap q.1 q.2 := since.owned q_own
  have asked := Since.grant grant
  have shifted := Since.changes (H := H) shift
    (by simpa using ⟨grant.owned, asked.owned block.taken⟩)
  have shifted_taken := shifted.owned grant.owned
  have grown : Since H [] [(r 4 - BitVec.ofNat 64 deep, low), (d, L.step * cap)] _ heap m2 :=
    (asked.parts (by simp [Part.refl])).trans shifted (by simp)
      (by simpa using ⟨.inr new, .inl (.inr .refl)⟩)
  have whole := since.trans grown (by simp)
    (by simpa using ⟨.inl (.inr (.inr lower)), .inr block.fresh⟩)
  have whole := whole.trans freed (fun q mem => by
    obtain ⟨rfl, some⟩ := old q mem
    exact ⟨some, block.fresh⟩) (by simpa using .inl (.inr (.inr lower)))
  have header := Since.changes stored (by simpa using whole.owned owns.object)
  have whole := whole.trans header (by simp) (by simpa using .inl (.inr (.inl .refl)))
  have after : H.Keeps [(d, L.step * cap), (r 4 - BitVec.ofNat 64 deep, low), (h, 24)] m2 out := by
    refine Heap.Keeps.trans (freed.keeps.mono fun q mem => ?_) (header.keeps.mono (by simp))
    rcases List.mem_append.mp mem with mem | mem
    · simp [(old q mem).1]
    · simp_all
  have keeps := (grown.keeps.mono (by simp)).trans after
  have offOld {x : Word} {j : Nat} (mine : H.Owned m x j) : Apart (d, L.step * cap) (x, j) :=
    block.apart mine
  have copy {x : Word} {j : Nat} (mine : H.Owned m x j)
      (one : Apart (r 4 - BitVec.ofNat 64 deep, low) (x, j)) (two : Apart (h, 24) (x, j)) :
      Copy heap out x x j ∧ H.Owned out x j :=
    ⟨keeps_copy keeps (own (q := (x, j)) mine) (by simpa using ⟨offOld mine, one, two⟩),
      whole.owned mine⟩
  have stream := copy owns.stream (one.mono lower) five
  have data := copy owns.bytes (two.mono lower) six
  have saved := copy (taken_part owns.stack top) halves (three.mono top).symm
  have argument := copy owns.pair (four.mono lower) seven
  have fresh := (((RowBlock.granted (fun _ => user_low) since grant pos).since shifted).freed freed
    (by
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
    exact ⟨shown, argument.2, by x_fact⟩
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

end BtcLean.Impl.ISA.X86.Parse
