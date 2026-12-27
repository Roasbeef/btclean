import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.HashPairs
import BtcLean.Impl.ISA.RV64.Chain.RowWords

/-!
  # Appending to a full row of hashes in Core on RV64

  A vector of hashes that is full moves to a block of twice the size before it
  takes a further hash. The function asks for the new block, stores the new
  hash, copies the old ones and returns the old block.

  Checked claims:
  * `leads_growHashes`: the vector then leads to the new block, which holds
    the old hashes and the new one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell v b c a : Word} {n cap : Nat}
  {m mid start heap out : Memory} {r u : Nat → Word}

/-- The memory of the function's frame. The old block is at `b`. -/
structure Saved (p : Permissions) (lib : Library) (cell v b : Word) (cap : Nat)
    (r : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 104#64) 8 = readLE heap cell 8
  /-- The end of the old block. -/
  full : readLE heap (v + 16#64) 8 = b + BitVec.ofNat 64 (32 * cap)

/-- The frame survives a call that keeps its bytes. -/
theorem Saved.copied (h : Saved p lib cell v b cap r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 112#64) (r 2 - 112#64) 112) (vector : Copy mid heap v v 24)
    (guard : Copy mid heap cell cell 8) : Saved p lib cell v b cap r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, full⟩ := h
  constructor <;> rv_fact

/-- The frame survives a store elsewhere and a call. -/
theorem Saved.changed {k : Nat} (h : Saved p lib cell v b cap r mid)
    (stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208))
    (own : Owned p.readable p.writable 1 (a, k)) (one : Apart (r 2 - 4208#64, 4208) (v, 24))
    (two : Apart (r 2 - 4208#64, 4208) (a, k)) (three : Apart (a, k) (v, 24))
    (changes : Changes [(a, k), (r 2 - 4208#64, 4096)] mid heap) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap) : Saved p lib cell v b cap r heap := by
  have guardFixed := host.guardFixed
  refine h.copied host code ?_ ?_ ?_ <;> refine changes_copy changes ?_ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
    exact ⟨by region, by region⟩

/-- The registers between the parts of the function. -/
structure Growing (cell v b : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 112#64
  /-- The vector. -/
  u20 : u 20 = v
  /-- The old block. -/
  u21 : u 21 = b
  /-- The place of the new hash in the old block. -/
  u22 : u 22 = b + BitVec.ofNat 64 (32 * n)
  /-- The end of the old hashes. -/
  u23 : u 23 = b + BitVec.ofNat 64 (32 * n)
  /-- The address of the guard. -/
  u25 : u 25 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

/-- What the caller provides. The vector at `v` holds `n` hashes in a block for
`cap` hashes at `b`. -/
structure Full (p : Permissions) (H : Heap (Data p)) (v b : Word) (n cap : Nat) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4208#64, 4208)
  /-- The vector object. -/
  vector : Owned p.readable p.writable 8 (v, 24)
  /-- The block. -/
  block : Owned p.readable p.writable 16 (b, 32 * cap)
  /-- The new hash. -/
  source : Shown p.readable 1 (r 12, 32)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4208#64) 4208
  /-- So is the object. -/
  vectorTaken : H.Owned m v 24
  /-- So is the new hash. -/
  sourceTaken : H.Owned m (r 12) 32
  /-- The block is live. -/
  live : H.block m b (32 * cap)
  /-- The ranges are apart. -/
  one : Apart (r 2 - 4208#64, 4208) (v, 24)
  /-- The same for the block. -/
  two : Apart (r 2 - 4208#64, 4208) (b, 32 * cap)
  /-- The same for the object and the block. -/
  three : Apart (v, 24) (b, 32 * cap)
  /-- The new hash is not on the stack of the function. -/
  four : Apart (r 2 - 4208#64, 4208) (r 12, 32)
  /-- There is a hash. -/
  some : 0 < n
  /-- The hashes fit the block. -/
  fit : n ≤ cap
  /-- The block does not wrap around the address space. -/
  wrap : b.toNat + 32 * cap < 2 ^ 64
  /-- It is a block. -/
  nonzero : b ≠ 0#64
  /-- The new block is not too large. -/
  small : 64 * n ≤ largeLimit
  /-- The first field. -/
  first : readLE m v 8 = b
  /-- The second field. -/
  last : readLE m (v + 8#64) 8 = b + BitVec.ofNat 64 (32 * n)
  /-- The third field. -/
  full : readLE m (v + 16#64) 8 = b + BitVec.ofNat 64 (32 * cap)
  /-- The function gets the vector and the end of the hashes. -/
  r10 : r 10 = v
  /-- See above. -/
  r11 : r 11 = b + BitVec.ofNat 64 (32 * n)

/-- The function holds the new block at `c` and has changed nothing else but
its stack. -/
structure Grown (H : Heap (Data p)) (c : Word) (n : Nat) (r : Nat → Word) (m heap : Memory) :
    Prop where
  /-- The function may use the block. -/
  own : Owned p.readable p.writable 16 (c, 64 * n)
  /-- It does not wrap around the address space. -/
  wrap : c.toNat + 64 * n < 2 ^ 64
  /-- It is a block. -/
  nonzero : c ≠ 0#64
  /-- The block is live. -/
  live : H.block heap c (64 * n)
  /-- It was not in use at the start. -/
  free : ∀ x, Hits (c, 64 * n) x → ¬H.taken m x
  /-- The stack is in use. -/
  stack : H.Owned heap (r 2 - 4208#64) 4208
  /-- The other bytes in use have their old values. -/
  keeps : H.Keeps [(r 2 - 4208#64, 4208)] m heap
  /-- The other blocks are live. -/
  blocks : ∀ a k, H.block m a k → H.block heap a k
  /-- The block takes its part of the room. -/
  room : ∀ k, H.room m (k + units (64 * n)) → H.room heap k

/-- The allocator has granted the block. -/
theorem Grown.granted (site : Full p H v b n cap r m) (old : Changes [(r 2 - 4208#64, 4208)] m mid)
    (grant : H.Grant [(a, 4096)] mid heap (64 * n) c)
    (part : Part (a, 4096) (r 2 - 4208#64, 4208)) :
    Grown H c n r m heap := by
  obtain ⟨taken, block, room⟩ := Heap.same old (by simpa using site.stackTaken)
  have inside : ∀ q ∈ [(a, 4096)], ∃ s ∈ [(r 2 - 4208#64, 4208)], Part q s := by simpa using part
  refine ⟨⟨⟨grant.aligned, ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
    ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩, grant.fits, grant.nonzero,
    grant.live, fun x hit own => ?_, fun i lt => ?_,
    (Heap.Keeps.changes old (by simpa using site.stackTaken)).trans (grant.keeps.parts inside),
    fun a k live => grant.blocks a k (block ▸ live), fun k all => grant.room k (room ▸ all)⟩
  · obtain ⟨i, lt, rfl⟩ := hit.offset
    exact grant.fresh i lt (taken ▸ own)
  · exact grant.taken _ (taken ▸ site.stackTaken i lt)

/-- The function may change its stack and the block. -/
theorem Grown.changes (h : Grown H c n r m heap)
    (new : Changes [(c, 64 * n), (r 2 - 4208#64, 4208)] heap out) : Grown H c n r m out := by
  have own : ∀ q ∈ [(c, 64 * n), (r 2 - 4208#64, 4208)], H.Owned heap q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Heap.block_owned h.live, h.stack⟩
  obtain ⟨taken, block, room⟩ := Heap.same new own
  exact ⟨h.own, h.wrap, h.nonzero, block ▸ h.live, h.free, fun i lt => taken ▸ h.stack i lt,
    h.keeps.drop (Heap.Keeps.changes new own) fun i lt => h.free _ (hits_offset lt),
    fun a k live => block ▸ h.blocks a k live, fun k all => room ▸ h.room k all⟩

/-- The block is apart from every range that was in use. -/
theorem Grown.apart (h : Grown H c n r m heap) {a : Word} {k : Nat} (own : H.Owned m a k) :
    Apart (c, 64 * n) (a, k) := fun x hit other => h.free x hit (own.hit (r := (a, k)) other)

set_option maxRecDepth 65536 in
/-- The request for the new block. -/
theorem growStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : Full p H v b n cap r m)
    (room : ∃ k, H.room m (k + units (64 * n))) :
    Leads p lib ⟨coreRV64GrowHashesBase, r, m⟩
      (Reached (coreRV64GrowHashesBase + 96#64) fun u heap => ∃ c,
        Saved p lib cell v b cap r heap ∧ Growing cell v b n r u ∧ Grown H c n r m heap ∧
        u 9 = r 12 ∧ u 18 = BitVec.ofNat 64 (32 * n) ∧ u 19 = c + BitVec.ofNat 64 (64 * n) ∧
        u 24 = c) := by
  have site' := site
  obtain ⟨link, stack, vector, block, source, stackTaken, vectorTaken, sourceTaken, live, one, two,
    three, four, some, fit, wrap, nonzero, small, first, last, full, r10, r11⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host'
  have code' := code .growHashes
  have limit : 32 * n < 2 ^ 63 := by unfold largeLimit at small; omega
  rv_run code' 96
  rw [hash_count limit, show 18446744073709551615#64 >>> 6 = 288230376151711743#64 by decide]
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · unfold largeLimit at small
    bv_omega
  rv_run code' 96
  refine leads_branch (fun yes => absurd yes (row_ends some (by omega))) fun _ => ?_
  obtain ⟨sum, more, less, bytes⟩ := double small
  rv_run code' 96
  rw [sum]
  refine leads_branch (fun yes => absurd yes more) fun _ => ?_
  rv_run code' 96
  refine leads_branch (fun yes => absurd (ofNat_zero (by omega) yes) (by omega)) fun _ => ?_
  rv_run code' 96
  refine leads_branch (fun _ => ?_) fun no => absurd less no
  rv_run code' 96
  rw [bytes, add_sub_cancel_word]
  refine leads_pause (known := fun heap => Saved p lib cell v b cap r heap ∧
    Changes [(r 2 - 4208#64, 4208)] m heap) ⟨?_, ?_⟩ ?_
  · constructor <;> rv_fact
  · rv_fact
  rintro mid ⟨saved, old⟩
  have host := saved.host
  have code := saved.code
  have room' : ∃ k, H.room mid (k + units (64 * n)) := by
    rwa [(Heap.same old (by simpa using stackTaken)).2.2]
  have some' : 0 < 64 * n := by omega
  rv_heap (leads_new (n := 64 * n) cover) with q heap same keeps _
  rename_i grant
  have taken := (Heap.same old (by simpa using stackTaken)).1
  have grown := Grown.granted site' old grant (by region)
  have code' := code .growHashes
  rv_run code' 96
  refine reached ⟨q 10, saved.copied host code (keeps_copy keeps ?_ ?_)
    (keeps_copy keeps ?_ ?_) (fixed_copy same guardFixed), ?_, grown, ?_, ?_, ?_, rfl⟩
  · intro i lt
    rw [taken]
    exact taken_part stackTaken (by region) i lt
  · simp only [List.mem_singleton, forall_eq]
    region
  · intro i lt
    rw [taken]
    exact vectorTaken i lt
  · simp only [List.mem_singleton, forall_eq]
    region
  · constructor <;> rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
    exact BitVec.add_comm _ _

/-- The function has stored the new hash and copied `i` of the old ones. The
memory was `start` before that. -/
structure Moving (p : Permissions) (lib : Library) (cell v b c : Word) (n cap : Nat)
    (r : Nat → Word) (start : Memory) (i : Nat) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell v b cap r heap
  /-- The registers that keep their values. -/
  regs : Growing cell v b n r u
  /-- Only the new block and the stack have changed. -/
  old : Changes [(c, 64 * n), (r 2 - 4208#64, 4208)] start heap
  /-- The copied hashes. -/
  copied : Copy start heap c b (32 * i)
  /-- The new hash. -/
  last : Copy start heap (c + BitVec.ofNat 64 (32 * n)) (r 12) 32
  /-- The next place in the new block. -/
  u8 : u 8 = c + BitVec.ofNat 64 (32 * i)
  /-- The next old hash. -/
  u9 : u 9 = b + BitVec.ofNat 64 (32 * i)
  /-- The place of the new hash. -/
  u18 : u 18 = c + BitVec.ofNat 64 (32 * n)
  /-- The end of the new block. -/
  u19 : u 19 = c + BitVec.ofNat 64 (64 * n)
  /-- The new block. -/
  u24 : u 24 = c

set_option maxRecDepth 65536 in
/-- One round of the loop that copies the old hashes. -/
theorem growStep {i : Nat} (site : Full p H v b n cap r m) (grown : Grown H c n r m start)
    (lt : i < n) (now : Moving p lib cell v b c n cap r start i u heap) :
    Leads p lib ⟨coreRV64GrowHashesBase + 122#64, u, heap⟩ fun t =>
      t.pc = (if i + 1 = n then coreRV64GrowHashesBase + 150#64
        else coreRV64GrowHashesBase + 122#64) ∧
      Moving p lib cell v b c n cap r start (i + 1) t.regs t.mem := by
  obtain ⟨link, stack, vector, block, source, stackTaken, vectorTaken, sourceTaken, live, one, two,
    three, four, some, fit, wrap, nonzero, small, first, lastField, full, r10, r11⟩ := site
  obtain ⟨saved, regs, old, copied, last, u8, u9, u18, u19, u24⟩ := now
  have saved' := saved
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, full'⟩ := saved'
  have regs' := regs
  obtain ⟨u2, u20, u21, u22, u23, u25, kept⟩ := regs'
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .growHashes
  have from_ : Shown p.readable 1 (b + BitVec.ofNat 64 (32 * i), 32) :=
    shown_slice block.toShown (by omega)
  have to_ : Owned p.readable p.writable 1 (c + BitVec.ofNat 64 (32 * i), 32) :=
    owned_slice grown.own (by omega)
  have offStack : Apart (r 2 - 4208#64, 4208) (b + BitVec.ofNat 64 (32 * i), 32) :=
    two.mono_right (part_slice (by omega))
  have offStack' : Apart (r 2 - 4208#64, 4208) (c + BitVec.ofNat 64 (32 * i), 32) :=
    (grown.apart stackTaken).symm.mono_right (part_slice (by omega))
  have offBlock : Apart (c + BitVec.ofNat 64 (32 * i), 32) (b + BitVec.ofNat 64 (32 * i), 32) :=
    ((grown.apart (Heap.block_owned live)).mono (part_slice (by omega))).mono_right
      (part_slice (by omega))
  have offLast : Apart (c + BitVec.ofNat 64 (32 * i), 32) (c + BitVec.ofNat 64 (32 * n), 32) :=
    (slice_apart (by omega) (by have := grown.wrap; omega)).symm
  have offDone : Apart (c + BitVec.ofNat 64 (32 * i), 32) (c, 32 * i) := by
    simpa using slice_apart (a := c) (o := 0) (k := 32 * i) (q := 32 * i) (j := 32) (by omega)
      (by have := grown.wrap; omega)
  have offVector : Apart (c + BitVec.ofNat 64 (32 * i), 32) (v, 24) :=
    (grown.apart vectorTaken).mono (part_slice (by omega))
  have offC : Apart (r 2 - 4208#64, 4208) (c, 64 * n) := (grown.apart stackTaken).symm
  have inC : Part (c + BitVec.ofNat 64 (32 * i), 32) (c, 64 * n) := part_slice (by omega)
  have same : Copy start heap (b + BitVec.ofNat 64 (32 * i)) (b + BitVec.ofNat 64 (32 * i)) 32 :=
    changes_copy old (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(grown.apart (Heap.block_owned live)).mono_right (part_slice (by omega)), offStack⟩)
  rv_run code' 150
  rv_call (leads_copy (n := 32) bytes) with q out changes _
  rename_i both
  obtain ⟨_, both⟩ := both
  rw [show r 2 - 112#64 - 4096#64 = r 2 - 4208#64 from scratch_word _] at changes
  have offFrame : Apart (r 2 - 4208#64, 4096) (c, 64 * n) := offC.mono (.head (by decide))
  have changes' : Changes [(c, 64 * n), (r 2 - 4208#64, 4208)] start out := by
    refine old.trans fun x gap => changes x fun q mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact outside_part gap (.head _) inC
    · exact outside_part gap (.tail _ (.head _)) (by region)
  have copied' : Copy start out c b (32 * (i + 1)) := by
    refine copy_append (copy_keep copied changes ?_) (copy_trans both same)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨offDone, offFrame.mono_right (by simpa using part_slice (a := c) (o := 0) (by omega))⟩
  have last' : Copy start out (c + BitVec.ofNat 64 (32 * n)) (r 12) 32 := by
    refine copy_keep last changes ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨offLast, offFrame.mono_right (part_slice (by omega))⟩
  have saved : Saved p lib cell v b cap r out :=
    saved.changed stack to_ one offStack' offVector changes host code
  have step : c + (BitVec.ofNat 64 (32 * i) + 32#64) = c + BitVec.ofNat 64 (32 * (i + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have step' : b + (BitVec.ofNat 64 (32 * i) + 32#64) = b + BitVec.ofNat 64 (32 * (i + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  rv_run code' 122 150
  rw [step, step']
  have moving (u : Nat → Word) (regs : Growing cell v b n r u)
      (u8 : u 8 = c + BitVec.ofNat 64 (32 * (i + 1)))
      (u9 : u 9 = b + BitVec.ofNat 64 (32 * (i + 1))) (u18 : u 18 = c + BitVec.ofNat 64 (32 * n))
      (u19 : u 19 = c + BitVec.ofNat 64 (64 * n)) (u24 : u 24 = c) :
      Moving p lib cell v b c n cap r start (i + 1) u out :=
    ⟨saved, regs, changes', copied', last', u8, u9, u18, u19, u24⟩
  refine leads_branch (fun yes => ?_) fun no => ?_
  · by_cases end_ : i + 1 = n
    · refine .done ⟨by rw [ite_eq_left end_]; rfl, moving _ ?_ ?_ ?_ ?_ ?_ ?_⟩
      · constructor <;> (try dsimp only) <;> rv_fact
      all_goals rv_fact
    · exact absurd yes (offsets_ne (by omega) (by have := grown.wrap; omega))
  · refine .done ⟨by rw [ite_eq_right fun end_ => no (by rw [end_])]; rfl,
      moving _ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · constructor <;> (try dsimp only) <;> rv_fact
    all_goals rv_fact

/-- The loop that copies the old hashes. -/
theorem growLoop {i j : Nat} (site : Full p H v b n cap r m) (grown : Grown H c n r m start)
    (more : i + (j + 1) = n) (now : Moving p lib cell v b c n cap r start i u heap) :
    Leads p lib ⟨coreRV64GrowHashesBase + 122#64, u, heap⟩
      (Reached (coreRV64GrowHashesBase + 150#64)
        (Moving p lib cell v b c n cap r start n)) := by
  induction j generalizing i u heap with
  | zero =>
    refine (growStep site grown (by omega) now).mono fun t done => ?_
    rwa [ite_eq_left more, more] at done
  | succ j ih =>
    refine (growStep site grown (by omega) now).bind fun t done => ?_
    rw [ite_eq_right (by omega)] at done
    obtain ⟨pc, u, heap⟩ := t
    obtain ⟨rfl, now⟩ := done
    exact ih (by omega) now

set_option maxRecDepth 65536 in
/-- The function stores the new hash before it copies the old ones. -/
theorem growStore (site : Full p H v b n cap r m) (grown : Grown H c n r m start)
    (saved : Saved p lib cell v b cap r start) (regs : Growing cell v b n r u) (u9 : u 9 = r 12)
    (u18 : u 18 = BitVec.ofNat 64 (32 * n)) (u19 : u 19 = c + BitVec.ofNat 64 (64 * n))
    (u24 : u 24 = c) :
    Leads p lib ⟨coreRV64GrowHashesBase + 96#64, u, start⟩
      (Reached (coreRV64GrowHashesBase + 122#64) (Moving p lib cell v b c n cap r start 0)) := by
  obtain ⟨link, stack, vector, block, source, stackTaken, vectorTaken, sourceTaken, live, one, two,
    three, four, some, fit, wrap, nonzero, small, first, lastField, full, r10, r11⟩ := site
  have saved' := saved
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, full'⟩ := saved'
  have regs' := regs
  obtain ⟨u2, u20, u21, u22, u23, u25, kept⟩ := regs'
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .growHashes
  have to_ : Owned p.readable p.writable 1 (c + BitVec.ofNat 64 (32 * n), 32) :=
    owned_slice grown.own (by omega)
  have offStack : Apart (r 2 - 4208#64, 4208) (c + BitVec.ofNat 64 (32 * n), 32) :=
    (grown.apart stackTaken).symm.mono_right (part_slice (by omega))
  have offSource : Apart (c + BitVec.ofNat 64 (32 * n), 32) (r 12, 32) :=
    (grown.apart sourceTaken).mono (part_slice (by omega))
  have offVector : Apart (c + BitVec.ofNat 64 (32 * n), 32) (v, 24) :=
    (grown.apart vectorTaken).mono (part_slice (by omega))
  have inC : Part (c + BitVec.ofNat 64 (32 * n), 32) (c, 64 * n) := part_slice (by omega)
  rv_run code' 122
  rw [BitVec.add_comm (BitVec.ofNat 64 (32 * n)) c]
  rv_call (leads_copy (n := 32) bytes) with q out changes _
  rename_i both
  obtain ⟨_, both⟩ := both
  rw [show r 2 - 112#64 - 4096#64 = r 2 - 4208#64 from scratch_word _] at changes
  have changes' : Changes [(c, 64 * n), (r 2 - 4208#64, 4208)] start out := fun x gap =>
    changes x fun q mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact outside_part gap (.head _) inC
      · exact outside_part gap (.tail _ (.head _)) (.head (by decide))
  have saved : Saved p lib cell v b cap r out :=
    saved.changed stack to_ one offStack offVector changes host code
  rv_run code' 122
  refine leads_branch (fun yes => absurd yes (row_ends some (by omega))) fun _ => ?_
  rv_run code' 122
  refine reached ⟨saved, ?_, changes', copy_zero, both, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> rv_fact
  all_goals rv_fact

/-- The vector at `v` leads to a new block with the old hashes and the new
one. -/
structure Appended (H : Heap (Data p)) (v b c : Word) (n : Nat) (r : Nat → Word)
    (m heap : Memory) : Prop where
  /-- The program may use the block. -/
  own : Owned p.readable p.writable 16 (c, 64 * n)
  /-- It does not wrap around the address space. -/
  wrap : c.toNat + 64 * n < 2 ^ 64
  /-- It is a block. -/
  nonzero : c ≠ 0#64
  /-- The block is live. -/
  live : H.block heap c (64 * n)
  /-- It was not in use at the start. -/
  free : ∀ x, Hits (c, 64 * n) x → ¬H.taken m x
  /-- The first field. -/
  first : readLE heap v 8 = c
  /-- The second field. -/
  last : readLE heap (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * (n + 1))
  /-- The third field. -/
  full : readLE heap (v + 16#64) 8 = c + BitVec.ofNat 64 (64 * n)
  /-- The old hashes. -/
  copied : Copy m heap c b (32 * n)
  /-- The new hash. -/
  added : Copy m heap (c + BitVec.ofNat 64 (32 * n)) (r 12) 32
  /-- The stack is in use. -/
  stack : H.Owned heap (r 2 - 4208#64) 4208
  /-- So is the object. -/
  vector : H.Owned heap v 24
  /-- The other blocks are live. -/
  blocks : ∀ a k, H.block m a k → a ≠ b → H.block heap a k
  /-- The new block takes its part of the room. -/
  room : ∀ k, H.room m (k + units (64 * n)) → H.room heap k

/-- The effect of the whole function on memory. -/
theorem appended {fin : Memory} (site : Full p H v b n cap r m) (grown : Grown H c n r m start)
    (old : Changes [(c, 64 * n), (r 2 - 4208#64, 4208)] start heap)
    (copied : Copy start heap c b (32 * n))
    (last : Copy start heap (c + BitVec.ofNat 64 (32 * n)) (r 12) 32)
    (release : H.Release [(a, 4096)] heap out b (32 * cap))
    (part : Part (a, 4096) (r 2 - 4208#64, 4208)) (stores : Changes [(v, 24)] out fin)
    (one : readLE fin v 8 = c) (two : readLE fin (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * (n + 1)))
    (three : readLE fin (v + 16#64) 8 = c + BitVec.ofNat 64 (64 * n)) :
    H.Keeps [(v, 24), (b, 32 * cap), (r 2 - 4208#64, 4208)] m fin ∧
      Appended H v b c n r m fin := by
  have grown' := grown.changes old
  have blockTaken : H.Owned m b (32 * cap) := Heap.block_owned site.live
  have room : 0 < 32 * cap := by have := site.some; have := site.fit; omega
  have ne : c ≠ b := by
    rintro rfl
    refine grown.free (c + word 0) (hits_offset ?_) (blockTaken 0 room)
    have := site.some
    omega
  have offBlock : Apart (c, 64 * n) (b, 32 * cap) := grown.apart blockTaken
  have offVector : Apart (c, 64 * n) (v, 24) := grown.apart site.vectorTaken
  have offStack : Apart (c, 64 * n) (r 2 - 4208#64, 4208) := grown.apart site.stackTaken
  have liveOut : H.block out c (64 * n) := release.blocks c _ grown'.live ne
  have vectorOut : ∀ q ∈ [(v, 24)], H.Owned out q.1 q.2 := by
    simp only [List.mem_singleton, forall_eq]
    refine fun i lt => release.taken _ (grown'.keeps _ (site.vectorTaken i lt) fun q mem => ?_).2 ?_
    · obtain rfl := List.mem_singleton.mp mem
      exact site.one.reads i lt
    · exact site.three.symm.reads i lt
  obtain ⟨taken, block, roomSame⟩ := Heap.same stores vectorOut
  have second : H.Keeps [(v, 24), (b, 32 * cap), (r 2 - 4208#64, 4208)] heap out := by
    refine release.keeps.parts ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, .inr (.inl rfl), .refl⟩, _, .inr (.inr rfl), part⟩
  have keep : Copy heap fin c c (64 * n) := by
    refine copy_keep (rs := [(v, 24)]) (keeps_copy release.keeps (Heap.block_owned grown'.live) ?_)
      stores ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨offBlock.symm, (offStack.mono_right part).symm⟩
    · simp only [List.mem_singleton, forall_eq]
      exact offVector.symm
  have source {x : Word} {k : Nat} (own : H.Owned m x k)
      (gap : Apart (r 2 - 4208#64, 4208) (x, k)) : Copy m start x x k :=
    keeps_copy grown.keeps own (by simpa using gap)
  refine ⟨((grown'.keeps.mono (by simp)).trans second).trans
    ((Heap.Keeps.changes stores vectorOut).mono (by simp)), grown.own, grown.wrap, grown.nonzero,
    block ▸ liveOut, grown.free, one, two, three, ?_, ?_, fun i lt => taken ▸ release.taken _
      (grown'.stack i lt) (site.two.symm.reads i lt), fun i lt => taken ▸
      vectorOut (v, 24) (.head _) i lt, fun x k live other =>
      block ▸ release.blocks x k (grown'.blocks x k live) other, fun k more =>
      roomSame ▸ release.room k (grown'.room k more)⟩
  · refine copy_trans (copy_head keep (by omega)) (copy_trans copied (source ?_ ?_))
    · exact blockTaken.head _ (by have := site.fit; omega)
    · exact site.two.mono_right (.head (by have := site.fit; omega))
  · refine copy_trans (copy_slice keep ?_) (copy_trans last (source site.sourceTaken site.four))
    have := site.some
    omega

set_option maxRecDepth 65536 in
/-- The function returns the old block and stores the fields of the vector. -/
theorem growEnd (cover : lib.Covers (heapLibrary H)) (site : Full p H v b n cap r m)
    (grown : Grown H c n r m start) (now : Moving p lib cell v b c n cap r start n u heap) :
    Leads p lib ⟨coreRV64GrowHashesBase + 150#64, u, heap⟩
      (Handed H ⟨coreRV64GrowHashesBase, r, m⟩
        [(v, 24), (b, 32 * cap), (r 2 - 4208#64, 4208)]
        fun _ heap => ∃ c, Appended H v b c n r m heap) := by
  have grown' := grown.changes now.old
  have site' := site
  obtain ⟨link, stack, vector, block, source, stackTaken, vectorTaken, sourceTaken, live, one, two,
    three, four, some, fit, wrap, nonzero, small, first, lastField, full, r10, r11⟩ := site
  obtain ⟨saved, regs, old, copied, last, u8, u9, u18, u19, u24⟩ := now
  have saved' := saved
  obtain ⟨host, code, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, full'⟩ := saved'
  obtain ⟨u2, u20, u21, u22, u23, u25, kept⟩ := regs
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .growHashes
  rv_run code' 178
  rv_run code'
  refine leads_branch (fun yes => absurd yes nonzero) fun _ => ?_
  rv_run code'
  rw [add_sub_cancel_word]
  have size : 32 * cap < 2 ^ 64 := by omega
  have live' : H.block heap b (32 * cap) := grown'.blocks b _ live
  rv_heap (leads_delete (n := 32 * cap) cover) with q out same keeps _
  rename_i release
  have frame : Copy heap out (r 2 - 112#64) (r 2 - 112#64) 112 := by
    refine keeps_copy keeps (taken_part grown'.stack (by region)) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region⟩
  have guardCopy : Copy heap out cell cell 8 := fixed_copy same guardFixed
  have code' := code .growHashes
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(v, 24)] out fin ∧ readLE fin v 8 = c ∧
    readLE fin (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * (n + 1)) ∧
    readLE fin (v + 16#64) 8 = c + BitVec.ofNat 64 (64 * n))
    ⟨by region, by rv_fact, ?_, by rv_fact⟩ ?_
  · rw [Nat.mul_succ, BitVec.ofNat_add]
    rv_fact
  rintro fin ⟨stores, first', last', full'⟩
  obtain ⟨all, done⟩ := appended site' grown old copied last release (by region) stores first'
    last' full'
  exact handed_back link rfl (by simp only [↓readPut]) (by rv_keeps) all ⟨c, done⟩

/-- `_M_realloc_insert` on a full vector of hashes, with the new hash at its
end. -/
theorem leads_growHashes (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : Full p H v b n cap r m)
    (room : ∃ k, H.room m (k + units (64 * n))) :
    Leads p lib ⟨coreRV64GrowHashesBase, r, m⟩
      (Handed H ⟨coreRV64GrowHashesBase, r, m⟩
        [(v, 24), (b, 32 * cap), (r 2 - 4208#64, 4208)]
        fun _ heap => ∃ c, Appended H v b c n r m heap) := by
  refine (growStart host code cover site room).bind ?_
  rintro ⟨_, u, start⟩ ⟨pc, c, saved, regs, grown, u9, u18, u19, u24⟩
  dsimp only at pc saved regs grown u9 u18 u19 u24
  subst pc
  refine (growStore site grown saved regs u9 u18 u19 u24).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  refine (growLoop (j := n - 1) site grown (by have := site.some; omega) now).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  exact growEnd cover site grown now

end BtcLean.Impl.ISA.RV64.Chain
