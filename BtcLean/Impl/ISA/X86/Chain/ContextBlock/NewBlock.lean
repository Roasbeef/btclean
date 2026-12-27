import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Enlarged

/-!
  # A new block for the height in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `Enlarged.step`: the function writes to its stack and copies the old contents.
  * `Enlarged.first`: the vector had no block.
  * `Enlarged.last`: the old block is free.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.CoreSpend (Data)
open BtcLean.Impl.ISA.RV64.Wide
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : Heap (Data p)} {S T : Word × Nat} {R Q : List (Word × Nat)}
  {vec b d : Word} {m h0 h1 heap fin : Memory} {spent cap size : Nat} {bytes : List UInt8}
  {x : UInt8}

/-- The new block is apart from all storage in use at the start. -/
theorem Enlarged.fresh (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap) :
    Unused H m (d, size) := (unused_grant e.grant).since e.held.since

/-- The new block is not on the stack. -/
theorem Enlarged.gap (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap) :
    Apart (d, size) S := e.fresh.apart e.taken

/-- The new block is not the old one. -/
theorem Enlarged.apart (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap) :
    Apart (d, size) (b, cap) := (unused_grant e.grant).apart e.held.vector.taken

/-- The steps since the request. -/
theorem Enlarged.since (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap) :
    Since H [] [S] 1 h0 heap := by
  have step : Since H [] [S] 1 h0 h1 := ((Since.grant e.grant).less (units_one e.small).le).parts
    (by simpa using e.low)
  refine step.trans (d := 0) (T := (d, size) :: R) (.changes e.stores ?_) (by simp) ?_
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨Heap.block_owned e.grant.live, fun q mem =>
      taken_part (step.owned (e.held.since.owned e.taken)) (e.inner q mem)⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨.inr (unused_grant e.grant), fun q mem => .inl ⟨S, by simp, e.inner q mem⟩⟩

/-- Storage in use at the start is still in use. -/
theorem Enlarged.owned {a : Word} {k : Nat}
    (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap) (own : H.Owned m a k) :
    H.Owned heap a k := e.since.owned (e.held.since.owned own)

/-- The old block is still in use. -/
theorem Enlarged.live (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap)
    (some : 0 < cap) : b ≠ 0#64 ∧ H.block heap b cap := by
  rcases e.held.vector.live with ⟨none, _⟩ | ⟨_, nonzero, live⟩
  · omega
  · exact ⟨nonzero, e.since.blocks _ _ some nonzero live (by simp)⟩

/-- The contents are still in the old block. -/
theorem Enlarged.old (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap) :
    Copy h0 heap b b cap := e.since.copy e.held.vector.taken (by
  simpa using (e.held.fresh.apart e.taken).symm)

/-- The function writes to its stack and to the start of the new block. -/
theorem Enlarged.step (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap)
    (stores : Changes ((d, bytes.length) :: Q) heap fin) (inside : ∀ q ∈ Q, ∃ r ∈ R, Part q r)
    (later : Later p heap fin) :
    Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 fin := by
  have more := e.more
  have wrap := e.grant.fits
  have part : Part (d + word bytes.length, 1) (d, size) := part_slice (by omega)
  have same : Copy heap fin (d + word bytes.length) (d + word bytes.length) 1 :=
    changes_copy stores (by
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨?_, fun q mem => ?_⟩
      · have := slice_apart (a := d) (o := 0) (k := bytes.length) (q := bytes.length) (j := 1)
          (by omega) (by omega)
        rw [BitVec.add_zero] at this
        exact this.symm
      · obtain ⟨r, own, part'⟩ := inside q mem
        exact ((e.gap.mono part).mono_right (part'.trans (e.inner r own))).symm)
  exact { e with
    stores := e.stores.trans (stores.parts (by
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨_, .inl rfl, .head (by omega)⟩, fun q mem => ?_⟩
      obtain ⟨r, own, part'⟩ := inside q mem
      exact ⟨r, .inr own, part'⟩))
    byte := by
      have := same 0 Nat.one_pos
      rw [BitVec.add_zero] at this
      exact this.trans e.byte
    later := e.later.frozen later }

/-- The function writes to its stack. -/
theorem Enlarged.stack (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap)
    (stores : Changes Q heap fin) (inside : ∀ q ∈ Q, ∃ r ∈ R, Part q r)
    (later : Later p heap fin) :
    Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 fin :=
  e.step (stores.parts fun q mem => ⟨q, .tail _ mem, .refl⟩) inside later

/-- The function has copied the contents. -/
theorem Enlarged.filled (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap)
    (copied : Copy heap fin d b bytes.length) : Copy h0 fin d b bytes.length :=
  copy_trans copied (copy_head e.old e.held.vector.fit)

/-- The copy survives changes of the stack. -/
theorem Enlarged.still (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap)
    (copied : Copy h0 heap d b bytes.length) (stores : Changes Q heap fin)
    (inside : ∀ q ∈ Q, ∃ r ∈ R, Part q r) : Copy h0 fin d b bytes.length :=
  copy_keep copied stores fun q mem => by
    obtain ⟨r, own, part'⟩ := inside q mem
    exact ((e.gap.mono (.head e.more.le)).mono_right (part'.trans (e.inner r own))).symm

/-- The vector had no block. -/
theorem Enlarged.first (e : Enlarged p H S T R vec m spent bytes x b d 0 size h0 h1 heap) :
    HeldBlock p H S m (spent + 1) (bytes ++ [x]) d size heap := by
  have none : bytes.length = 0 := Nat.le_zero.mp e.held.vector.fit
  exact e.held.renewed e.taken e.low e.inner e.grant e.more e.small e.own e.stores
    (fun i lt => by omega) e.byte (.inl ⟨rfl, rfl⟩) e.later

/-- The old block is free. -/
theorem Enlarged.last (e : Enlarged p H S T R vec m spent bytes x b d cap size h0 h1 heap)
    (copied : Copy h0 heap d b bytes.length) (some : 0 < cap)
    (release : H.Release [T] heap fin b cap)
    (later : Later p heap fin) :
    HeldBlock p H S m (spent + 1) (bytes ++ [x]) d size fin :=
  e.held.renewed e.taken e.low e.inner e.grant e.more e.small e.own e.stores copied e.byte
    (.inr ⟨some, release⟩) (e.later.frozen later)

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
