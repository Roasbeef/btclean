import BtcLean.Impl.ISA.RV64.Chain.HeldBlock

/-!
  # A new byte at the end of a vector

  Checked claims:
  * `HeldVector.pushed`: the block has room for the byte.
  * `HeldBlock.pushed`: the same when only the block is in memory.
  * `HeldVector.renewed`, `HeldBlock.renewed`: the contents move to a new block with room for the
    byte.
  * `HeldBlock.vector`: the function stores the pointers of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {vec a b d : Word} {c k spent : Nat}
  {S : Word × Nat} {bytes : List UInt8} {x : UInt8} {m heap fin mid : Memory}

/-- One more byte. -/
theorem Spells.snoc (h : Spells a bytes m) (last : m (a + word bytes.length) = x.toBitVec) :
    Spells a (bytes ++ [x]) m := by
  intro i lt
  rw [List.length_append, List.length_singleton] at lt
  by_cases before : i < bytes.length
  · rw [List.getElem_append_left before]
    exact h i before
  · obtain rfl : i = bytes.length := by omega
    rw [List.getElem_concat_length rfl]
    exact last

/-- The low byte of a stored word. -/
theorem read_one {v : Word} (h : readLE m a 1 = v) (same : v = x.toBitVec.setWidth 64) :
    m a = x.toBitVec := by
  rw [Btcd.RiscV.readByte, same] at h
  have low (y : BitVec 8) : (y.zeroExtend 64).setWidth 8 = y := by simp
  rw [← low (m a), h]
  exact low _

/-- The byte is written behind the contents. -/
theorem HeldVector.pushed (h : HeldVector p H S vec m spent bytes b c heap)
    (taken : H.Owned m S.1 S.2) (object : Part (vec, 24) S) (left : bytes.length < c)
    (stores : Changes [(b + word bytes.length, 1), (vec + 8#64, 8)] heap fin)
    (last : readLE fin (vec + 8#64) 8 = b + word (bytes.length + 1))
    (byte : fin (b + word bytes.length) = x.toBitVec) (still : Frozen p heap fin) :
    HeldVector p H S vec m spent (bytes ++ [x]) b c fin := by
  obtain ⟨vector, fresh, since, same⟩ := h
  have blockTaken := vector.taken
  obtain ⟨first, _, edge, fit, small, wrap, own, live, text⟩ := vector
  have mine : H.Owned m vec 24 := taken_part taken object
  have gap : Apart (b, c) (vec, 24) := fresh.apart mine
  have inside : Part (b + word bytes.length, 1) (b, c) := part_slice (by omega)
  have step : Since H [] [(b + word bytes.length, 1), (vec + 8#64, 8)] 0 heap fin := by
    refine .changes stores ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken_part blockTaken inside, taken_part (since.owned mine) (by region)⟩
  have gap' : Apart (b + word bytes.length, 1) (vec, 24) := gap.mono inside
  refine ⟨⟨?_, ?_, ?_, ?_, small, wrap, own, live.imp (fun none => by omega) ?_, .snoc ?_ byte⟩,
    fresh, (since.trans (d := 0) step (by simp) ?_), same.trans still⟩
  · rv_fact
  · rw [last, List.length_append, List.length_singleton]
  · rv_fact
  · rw [List.length_append, List.length_singleton]
    omega
  · rintro ⟨some, nonzero, live⟩
    exact ⟨some, nonzero, step.blocks _ _ some nonzero live (by simp)⟩
  · refine text.copied (changes_copy stores ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · have := slice_apart (a := b) (o := 0) (k := bytes.length) (q := bytes.length) (j := 1)
        (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · exact (gap.mono (.head (by omega))).symm.mono (by region)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨.inr fun y hit => fresh y (inside y hit), ?_⟩
    refine .inl ⟨S, rfl, ?_⟩
    exact (show Part (vec + 8#64, 8) (vec, 24) by region).trans object

/-- The byte is written behind the contents of a block, and the function writes to the ranges `R` of
its stack. -/
theorem HeldBlock.pushed {R : List (Word × Nat)} (h : HeldBlock p H S m spent bytes b c heap)
    (taken : H.Owned m S.1 S.2) (inner : ∀ q ∈ R, Part q S) (left : bytes.length < c)
    (stores : Changes ((b + word bytes.length, 1) :: R) heap fin)
    (byte : fin (b + word bytes.length) = x.toBitVec) (still : Frozen p heap fin) :
    HeldBlock p H S m spent (bytes ++ [x]) b c fin := by
  obtain ⟨some, fit, small, wrap, own, nonzero, live, text, fresh, since, same⟩ := h
  have inside : Part (b + word bytes.length, 1) (b, c) := part_slice (by omega)
  have step : Since H [] ((b + word bytes.length, 1) :: R) 0 heap fin := by
    refine .changes stores ?_
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨taken_part (Heap.block_owned live) inside, fun q mem =>
      taken_part (since.owned taken) (inner q mem)⟩
  refine ⟨some, ?_, small, wrap, own, nonzero, step.blocks _ _ some nonzero live (by simp),
    .snoc ?_ byte, fresh, since.trans (d := 0) step (by simp) ?_, same.trans still⟩
  · rw [List.length_append, List.length_singleton]
    omega
  · refine text.copied (changes_copy stores ?_)
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨?_, fun q mem => ((fresh.apart taken).mono (.head fit)).symm.mono (inner q mem)⟩
    have := slice_apart (a := b) (o := 0) (k := bytes.length) (q := bytes.length) (j := 1)
      (by omega) (by omega)
    rwa [BitVec.add_zero] at this
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨.inr fun y hit => fresh y (inside y hit), fun q mem => .inl ⟨S, by simp, inner q mem⟩⟩

/-- The contents have moved to a new block at `d` with room for `k` bytes, and the byte is written
behind them. The called functions use the stack `T`, and the function itself writes to the ranges
`R` of its stack. -/
theorem renewed {h1 h2 : Memory} {T : Word × Nat} {R : List (Word × Nat)}
    (text : Spells b bytes heap) (blockTaken : H.Owned heap b c) (fresh : Unused H m (b, c))
    (since : Since H [] [S] spent m heap) (same : Frozen p m heap) (taken : H.Owned m S.1 S.2)
    (low : Part T S) (inner : ∀ q ∈ R, Part q S) (grant : H.Grant [T] heap h1 k d)
    (more : bytes.length < k) (small : k ≤ 57344) (own : Owned p.readable p.writable 1 (d, k))
    (old : Changes ((d, k) :: R) h1 h2) (copied : Copy heap h2 d b bytes.length)
    (byte : h2 (d + word bytes.length) = x.toBitVec)
    (back : (c = 0 ∧ fin = h2) ∨ 0 < c ∧ H.Release [T] h2 fin b c) (still : Frozen p heap fin) :
    HeldBlock p H S m (spent + 1) (bytes ++ [x]) d k fin := by
  have new : Unused H heap (d, k) := unused_grant grant
  have new' : Unused H m (d, k) := new.since since
  have offBlock : Apart (d, k) (b, c) := new.apart blockTaken
  have offStack : Apart (d, k) S := new'.apart taken
  have step1 : Since H [] [S] (spent + 1) m h1 := since.trans
    ((Since.grant grant).less (d := 1) (units_one small).le) (by simp)
    (by simpa using .inl low)
  have live1 : H.block h1 d k := grant.live
  have step2' : Since H [] ((d, k) :: R) 0 h1 h2 := .changes old (by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨Heap.block_owned live1, fun q mem => taken_part (step1.owned taken) (inner q mem)⟩)
  have step2 : Since H [] [S] (spent + 1) m h2 := step1.trans (d := 0) step2' (by simp) (by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨.inr new', fun q mem => .inl ⟨S, by simp, inner q mem⟩⟩)
  have live2 : H.block h2 d k := step2'.blocks _ _ (by omega) grant.nonzero live1 (by simp)
  have both : Since H [] [S] (spent + 1) m fin ∧ H.block fin d k ∧ Copy h2 fin d d k := by
    rcases back with ⟨_, rfl⟩ | ⟨some, release⟩
    · exact ⟨step2, live2, fun _ _ => rfl⟩
    · have step3 := Since.release release
      refine ⟨step2.trans (d := 0) step3 (by simpa using ⟨some, fresh⟩) (by simpa using .inl low),
        step3.blocks _ _ (by omega) grant.nonzero live2 fun g mem eq => ?_,
        keeps_copy step3.keeps (Heap.block_owned live2) ?_⟩
      · obtain rfl := List.mem_singleton.mp mem
        refine offBlock d ?_ ?_
        · rw [Hits, BitVec.sub_self]
          exact Nat.zero_lt_of_lt more
        · rw [Hits, eq, BitVec.sub_self]
          exact some
      · simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq]
        exact ⟨offBlock.symm, (offStack.mono_right low).symm⟩
  obtain ⟨step3, live3, copy⟩ := both
  refine ⟨by omega, ?_, by unfold largeLimit; omega, grant.fits, own, grant.nonzero, live3,
    .snoc ?_ ?_, new', step3, same.trans still⟩
  · rw [List.length_append, List.length_singleton]
    omega
  · exact text.copied (copy_trans (copy_head copy (by omega)) copied)
  · exact (copy _ more).trans byte

/-- The contents of a vector have moved to a new block. -/
theorem HeldVector.renewed {h1 h2 : Memory} {T : Word × Nat} {R : List (Word × Nat)}
    (h : HeldVector p H S vec m spent bytes b c heap)
    (taken : H.Owned m S.1 S.2) (low : Part T S)
    (inner : ∀ q ∈ R, Part q S) (grant : H.Grant [T] heap h1 k d) (more : bytes.length < k)
    (small : k ≤ 57344) (own : Owned p.readable p.writable 1 (d, k))
    (old : Changes ((d, k) :: R) h1 h2) (copied : Copy heap h2 d b bytes.length)
    (byte : h2 (d + word bytes.length) = x.toBitVec)
    (back : (c = 0 ∧ fin = h2) ∨ 0 < c ∧ H.Release [T] h2 fin b c) (still : Frozen p heap fin) :
    HeldBlock p H S m (spent + 1) (bytes ++ [x]) d k fin :=
  Chain.renewed h.vector.same h.vector.taken h.fresh h.since h.same taken low inner grant more small
    own old copied byte back still

/-- The contents of a block have moved to a new block, and the old block is free. -/
theorem HeldBlock.renewed {h1 h2 : Memory} {T : Word × Nat} {R : List (Word × Nat)}
    (h : HeldBlock p H S m spent bytes b c heap)
    (taken : H.Owned m S.1 S.2) (low : Part T S)
    (inner : ∀ q ∈ R, Part q S) (grant : H.Grant [T] heap h1 k d) (more : bytes.length < k)
    (small : k ≤ 57344) (own : Owned p.readable p.writable 1 (d, k))
    (old : Changes ((d, k) :: R) h1 h2) (copied : Copy heap h2 d b bytes.length)
    (byte : h2 (d + word bytes.length) = x.toBitVec) (back : H.Release [T] h2 fin b c)
    (still : Frozen p heap fin) : HeldBlock p H S m (spent + 1) (bytes ++ [x]) d k fin :=
  Chain.renewed h.text (Heap.block_owned h.live) h.fresh h.since h.same taken low inner grant more
    small own old copied byte (.inr ⟨h.some, back⟩) still

/-- The function stores the pointers of a vector for its block. -/
theorem HeldBlock.vector (h : HeldBlock p H S m spent bytes b c heap) (taken : H.Owned m S.1 S.2)
    (object : Part (vec, 24) S) (stores : Changes [(vec, 24)] heap fin) (one : readLE fin vec 8 = b)
    (two : readLE fin (vec + 8#64) 8 = b + word bytes.length)
    (three : readLE fin (vec + 16#64) 8 = b + word c) (still : Frozen p heap fin) :
    HeldVector p H S vec m spent bytes b c fin := by
  have held := h.stack taken stores (by simpa using object) still
  exact ⟨⟨one, two, three, held.fit, held.small, held.wrap, held.own,
    .inr ⟨held.some, held.nonzero, held.live⟩, held.text⟩, held.fresh, held.since, held.same⟩

end BtcLean.Impl.ISA.RV64.Chain
