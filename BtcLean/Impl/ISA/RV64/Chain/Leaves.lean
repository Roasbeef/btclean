import BtcLean.Impl.ISA.RV64.Chain.MerkleStore

/-!
  # A new vector with the leaves of a merkle tree on RV64

  Core copies the hashes of the transactions into a new block of the heap and
  gives it to `ComputeMerkleRoot`. Afterwards it returns the block that the
  vector then holds.

  Checked claims:
  * `Fresh.granted`, `Fresh.none`: the vector with a block or without one.
  * `Fresh.site`, `Fresh.row`: it meets the duties of `ComputeMerkleRoot`.
  * `Fresh.finish`: after the return of the block nothing else in use has
    changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell a b c d : Word}
  {n k size : Nat} {m mid heap out fin : Memory} {r q : Nat → Word} {xs : List Hash256}
  {S : Word × Nat}

/-- The function holds a new block for `n` hashes at `c`, or no block for no
hashes. It has changed nothing else but its stack `S`. -/
structure Fresh (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (c : Word) (n : Nat)
    (m heap : Memory) : Prop where
  /-- The function may use the block. -/
  own : Owned p.readable p.writable 16 (c, 32 * n)
  /-- It does not wrap around the address space. -/
  wrap : c.toNat + 32 * n < 2 ^ 64
  /-- It is live. -/
  live : 0 < n → c ≠ 0#64 ∧ H.block heap c (32 * n)
  /-- Without hashes there is no block. -/
  null : n = 0 → c = 0#64
  /-- The block was not in use at the start. -/
  free : ∀ x, Hits (c, 32 * n) x → ¬H.taken m x
  /-- The stack is in use. -/
  stack : H.Owned heap S.1 S.2
  /-- The other bytes in use have their old values. -/
  keeps : H.Keeps [S] m heap
  /-- The other blocks are live. -/
  blocks : ∀ a k, H.block m a k → H.block heap a k
  /-- The block takes its part of the room. -/
  room : ∀ k, H.room m (k + units (32 * n)) → H.room heap k

/-- The allocator has granted the block. -/
theorem Fresh.granted (own : H.Owned m S.1 S.2) (old : Changes [S] m mid)
    (grant : H.Grant [(a, 4096)] mid heap (32 * n) c) (part : Part (a, 4096) S) (some : 0 < n) :
    Fresh p H S c n m heap := by
  obtain ⟨taken, block, room⟩ := Heap.same old (by simpa using own)
  have inside : ∀ q ∈ [(a, 4096)], ∃ s ∈ [S], Part q s := by simpa using part
  refine ⟨⟨⟨grant.aligned, ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
    ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩, grant.fits,
    fun _ => ⟨grant.nonzero, grant.live⟩, fun none => absurd none (by omega),
    fun x hit own => ?_, fun i lt => ?_,
    (Heap.Keeps.changes old (by simpa using own)).trans (grant.keeps.parts inside),
    fun a k live => grant.blocks a k (block ▸ live), fun k all => grant.room k (room ▸ all)⟩
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    exact grant.fresh i lt (taken ▸ own)
  · exact grant.taken _ (taken ▸ own i lt)

/-- No hashes need no block. -/
theorem Fresh.none (own : H.Owned m S.1 S.2) (old : Changes [S] m heap) :
    Fresh p H S 0#64 0 m heap := by
  obtain ⟨taken, block, room⟩ := Heap.same old (by simpa using own)
  refine ⟨⟨⟨rfl, by decide, fun i lt => absurd lt (by omega)⟩, by decide,
    fun i lt => absurd lt (by omega)⟩, by decide, fun some => absurd some (by omega), fun _ => rfl,
    fun x hit => absurd hit (Nat.not_lt_zero _), fun i lt => taken ▸ own i lt,
    .changes old (by simpa using own), fun a k live => block ▸ live,
    fun k all => room ▸ room_part all⟩

/-- The function may change its stack and the block. -/
theorem Fresh.changes (h : Fresh p H S c n m heap) (new : Changes [(c, 32 * n), S] heap out) :
    Fresh p H S c n m out := by
  have own : ∀ q ∈ [(c, 32 * n), S], H.Owned heap q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, h.stack⟩
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact fun i lt => absurd lt (by omega)
    · exact Heap.block_owned (h.live pos).2
  obtain ⟨taken, block, room⟩ := Heap.same new own
  exact ⟨h.own, h.wrap, fun pos => block ▸ h.live pos, h.null, h.free,
    fun i lt => taken ▸ h.stack i lt,
    h.keeps.drop (Heap.Keeps.changes new own) fun i lt => h.free _ (hits_offset lt),
    fun a k live => block ▸ h.blocks a k live, fun k all => room ▸ h.room k all⟩

/-- The block is apart from every range that was in use. -/
theorem Fresh.apart (h : Fresh p H S c n m heap) (own : H.Owned m a k) :
    Apart (c, 32 * n) (a, k) := fun x hit other => h.free x hit (own.hit (r := (a, k)) other)

/-- The places for the results at `R` and `F`, apart from the stack `S`. A null
pointer `F` means that the caller does not ask for the flag. -/
structure Places (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (R F : Word)
    (m : Memory) : Prop where
  /-- The stack is in use. -/
  stack : H.Owned m S.1 S.2
  /-- The place of the root. -/
  result : Owned p.readable p.writable 1 (R, 32)
  /-- It is in use. -/
  taken : H.Owned m R 32
  /-- It is not on the stack. -/
  gap : Apart S (R, 32)
  /-- The place of the flag. -/
  flag : F = 0#64 ∨ Owned p.readable p.writable 1 (F, 1) ∧ H.Owned m F 1 ∧ Apart S (F, 1) ∧
    Apart (R, 32) (F, 1)

/-- A range that stays in use. -/
theorem Fresh.owned (h : Fresh p H S c n m heap) (own : H.Owned m a k) (gap : Apart S (a, k)) :
    H.Owned heap a k := fun i lt => by
  refine (h.keeps _ (own i lt) (outside_iff.mpr fun q mem hit => ?_)).2
  rw [List.mem_singleton] at mem
  subst mem
  exact gap _ hit (hits_offset lt)

/-- Replace the registers by variables of which only the listed facts are
known. -/
theorem leads_forget {pc : Word} {u : Nat → Word} {post : State → Prop}
    {known : (Nat → Word) → Prop} (now : known u)
    (k : ∀ q, known q → Leads p lib ⟨pc, q, m⟩ post) : Leads p lib ⟨pc, u, m⟩ post := k u now

/-- A vector on the stack with the block meets the duties of
`ComputeMerkleRoot`. -/
theorem Fresh.site {v R F : Word} (h : Fresh p H S c n m heap) (at_ : Places p H S R F m)
    (stack : Owned p.readable p.writable 16 (q 2 - 4320#64, 4320))
    (vector : Owned p.readable p.writable 8 (v, 24)) (one : Part (q 2 - 4320#64, 4320) S)
    (two : Part (v, 24) S) (apart : Apart (q 2 - 4320#64, 4320) (v, 24))
    (small : 64 * n ≤ largeLimit) (link : (q 1).toNat % 2 = 0) (q10 : q 10 = R) (q11 : q 11 = v)
    (q12 : q 12 = F) : RootSite p H v c n n q heap := by
  have block := h.apart at_.stack
  have offResult := h.apart at_.taken
  subst q10 q12
  refine ⟨link, stack, vector, at_.result, ?_, taken_part h.stack one, taken_part h.stack two,
    h.owned at_.taken at_.gap, apart, (block.mono_right one).symm, (block.mono_right two).symm,
    at_.gap.mono one, at_.gap.mono two, offResult, small, q11⟩
  refine at_.flag.imp_right fun ⟨own, taken, gap, far⟩ => ?_
  exact ⟨own, h.owned taken gap, gap.mono one, gap.mono two, far, h.apart taken⟩

/-- The vector holds the hashes. -/
theorem Fresh.row {v : Word} (h : Fresh p H S c n m heap) (size : xs.length = n)
    (row : Hashes c xs heap) (first : readLE heap v 8 = c)
    (last : readLE heap (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * n))
    (full : readLE heap (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * n)) :
    Row p H v c n xs heap :=
  ⟨first, by rw [size]; exact last, full, h.own, h.wrap, h.live, size.le, row⟩

/-- `ComputeMerkleRoot` keeps the frame of its caller. -/
theorem Fresh.frame {v : Word} (h : Fresh p H S c n m heap)
    (at_ : Places p H S (q 10) (q 12) m) (keeps : H.Keeps (rootRanges v c n q) heap out)
    (part : Part (a, k) S) (one : Apart (q 2 - 4320#64, 4320) (a, k))
    (two : Apart (v, 24) (a, k)) : Copy heap out a a k := by
  refine keeps_copy keeps (taken_part h.stack part) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨two, (h.apart at_.stack).mono_right part, ?_, (at_.gap.mono part).symm, one⟩
  by_cases null : q 12 = 0#64
  · rw [flagSize, ite_eq_left null]
    exact fun x hit => absurd hit (Nat.not_lt_zero _)
  · obtain ⟨_, _, gap, _⟩ := at_.flag.resolve_left null
    rw [flagSize, ite_eq_right null]
    exact (gap.mono part).symm

/-- The stack is in use after `ComputeMerkleRoot`, apart from the block that the
vector then holds. -/
theorem Fresh.held {v : Word} (h : Fresh p H S c n m heap) (own : H.Owned m S.1 S.2)
    (done : Rooted p H v c n n q heap xs d size out) (part : Part (a, k) S) :
    H.Owned out a k ∧ Apart (d, 32 * size) (a, k) := by
  have gap := h.apart own
  refine ⟨fun i lt => ?_, fun x hit other => ?_⟩
  · have mine := part _ (hits_offset lt)
    exact done.used _ (h.stack.hit mine) fun hit => gap _ hit mine
  · have mine := part x other
    exact gap x (done.from_ x hit (h.stack.hit mine)) mine

/-- What the caller of the whole computation learns. The old blocks are live, and
nothing else in use has changed. -/
structure Finished (H : Heap (Data p)) (S : Word × Nat) (R F : Word) (n : Nat) (xs : List Hash256)
    (m heap : Memory) : Prop where
  /-- The root. -/
  root : Spells R (computeMerkleRoot xs).1.bytes heap
  /-- The flag. -/
  flag : F ≠ 0#64 → readLE heap F 1 = if (computeMerkleRoot xs).2 then 1#64 else 0#64
  /-- Other bytes in use have their old values. -/
  keeps : H.Keeps [(R, 32), (F, flagSize F), S] m heap
  /-- Bytes in use stay in use. -/
  used : ∀ x, H.taken m x → H.taken heap x
  /-- The blocks are live. -/
  blocks : ∀ a k, 0 < k → a ≠ 0#64 → H.block m a k → H.block heap a k
  /-- The function takes the block for the leaves and at most one of twice the
  size. -/
  room : ∀ k, H.room m (k + units (64 * n) + units (32 * n)) → H.room heap k

/-- The state after the return of the block. -/
theorem Fresh.finish {v : Word} (h : Fresh p H S c n m heap)
    (at_ : Places p H S (q 10) (q 12) m) (one : Part (q 2 - 4320#64, 4320) S)
    (two : Part (v, 24) S) (keeps : H.Keeps (rootRanges v c n q) heap out)
    (done : Rooted p H v c n n q heap xs d size out)
    (gone : 0 < size → H.Release [(a, 4096)] out fin d (32 * size))
    (none : size = 0 → fin = out) (part : Part (a, 4096) S) :
    Finished H S (q 10) (q 12) n xs m fin := by
  have used (x : Word) (own : H.taken m x) : H.taken heap x := by
    by_cases mine : Hits S x
    · exact h.stack.hit mine
    · exact (h.keeps x own (outside_iff.mpr (by simpa using mine))).2
  have away (x : Word) (own : H.taken heap x) (old : H.taken m x) : ¬Hits (d, 32 * size) x :=
    fun hit => h.free x (done.from_ x hit own) old
  have still (x : Word) (own : H.taken m x) : H.taken out x :=
    done.used x (used x own) fun hit => h.free x hit own
  have after (x : Word) (own : H.taken m x) : H.taken fin x := by
    rcases Nat.eq_zero_or_pos size with zero | pos
    · rw [none zero]
      exact still x own
    · exact (gone pos).taken x (still x own) (Nat.not_lt.mp (away x (used x own) own))
  have quiet (x : Word) (own : H.taken m x) (gap : ¬Hits S x) :
      fin x = out x := by
    rcases Nat.eq_zero_or_pos size with zero | pos
    · rw [none zero]
    · refine (gone pos).kept x (still x own) (outside_iff.mpr fun q mem hit => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact away x (used x own) own hit
      · exact gap (part x hit)
  have copy {a : Word} {k : Nat} (own : H.Owned m a k) (gap : Apart S (a, k)) :
      Copy out fin a a k := fun i lt => quiet _ (own i lt) fun hit => gap _ hit (hits_offset lt)
  refine ⟨spells_copy done.root ?_, fun asked => ?_, fun x own gap => ?_, fun x own => ?_,
    fun a k pos nonzero live => ?_,
    fun k all => ?_⟩
  · rw [Hash256.bytes, Hash256.length_val]
    exact copy at_.taken at_.gap
  · obtain ⟨_, taken, gap, _⟩ := at_.flag.resolve_left asked
    rw [← done.flag asked]
    have := copy taken gap
    rv_fact
  · have gap := outside_iff.mp gap
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at gap
    obtain ⟨one', two', three⟩ := gap
    refine ⟨(quiet x own three).trans ((keeps x (used x own) (outside_iff.mpr ?_)).1.trans
      (h.keeps x own (outside_iff.mpr (by simpa using three))).1), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun hit => three (two x hit), fun hit => h.free x hit own, two', one',
        fun hit => three (one x hit)⟩
    · exact after x own
  · exact after x own
  · have mine : H.taken m a := by
      have := H.inside m a k live 0 pos
      rwa [word, BitVec.add_zero] at this
    have ne : a ≠ c := by
      rcases Nat.eq_zero_or_pos n with zero | some
      · exact h.null zero ▸ nonzero
      · rintro rfl
        refine h.free a ?_ mine
        rw [Hits, BitVec.sub_self]
        exact Nat.mul_pos (by decide) some
    have kept := done.blocks a k (h.blocks a k live) ne
    rcases Nat.eq_zero_or_pos size with zero | some
    · rwa [none zero]
    · refine (gone some).blocks a k kept ?_
      rintro rfl
      refine away a (used a mine) mine ?_
      rw [Hits, BitVec.sub_self]
      exact Nat.mul_pos (by decide) some
  · have left := done.room k (h.room _ all)
    rcases Nat.eq_zero_or_pos size with zero | pos
    · rwa [none zero]
    · exact (gone pos).room k left

end BtcLean.Impl.ISA.RV64.Chain
