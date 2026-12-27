import BtcLean.Impl.ISA.X86.Chain.ReadToken.Ask

/-!
  # The end of the old block in Core's script reader on x86-64

  Checked claims:
  * `readFree`: after the copy the vector leads to the new block, and the old
    block has gone back to the allocator.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector BytesAt Since Spells Unused add_sub_cancel_word
  changes_copy changes_frozen fixed_copy keeps_copy taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {g : Flags} {ptr b src d : Word} {c : Nat} {old bytes data : List UInt8} {m heap : Memory}
  {gone : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The vector gets the new block. -/
theorem readPublish {w : Nat → Word} (host : Host p lib fs)
    (site : ReadSite p H r ptr b c old bytes m) (regs : ReadRegs r w)
    (frame : ReadFrame p fs r m heap) (w0 : w 0 = d) (w8 : w 8 = BitVec.ofNat 64 data.length)
    (w14 : w 14 = u 14) (w15 : w 15 = u 15) (cur : readLE heap (r 7) 8 = src)
    (since : Since H gone (readRanges r b c) data.length m heap)
    (gone_ : ∀ g ∈ gone, g = (b, c) ∧ 0 < c) (own : Owned (reads p) (writes p) 1 (d, data.length))
    (wrap : d.toNat + data.length < 2 ^ 64) (some : 0 < data.length)
    (small : data.length ≤ largeLimit) (nonzero : d ≠ 0#64)
    (live : H.block heap d data.length) (fresh : Unused H m (d, data.length))
    (written : Spells d data heap) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 488#64, w, g, heap, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 262#64) fs (ReadFilled p H fs r b c data m src u)) := by
  have ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, _, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  have ⟨w4, w5, w12, w3, df'⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := frame.code .getScriptOp
  have mine : H.Owned heap (r 1) 24 := fun i lt =>
    since.used _ (objectTaken i lt) (outside_iff.mpr fun g mem hit => by
      rw [(gone_ g mem).1] at hit
      exact blockObject _ hit (hits_offset lt))
  x_run code' 262
  refine leads_pause (known := fun out => Changes [(r 1, 24)] heap out ∧
    readLE out (r 1) 8 = d ∧ readLE out (r 1 + 8#64) 8 = d + BitVec.ofNat 64 data.length ∧
    readLE out (r 1 + 16#64) 8 = d + BitVec.ofNat 64 data.length)
    ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro out ⟨stores, first, last, edge⟩
  have taken : ∀ q ∈ [(r 1, 24)], H.Owned heap q.1 q.2 := by simpa using mine
  have same := changes_frozen (p := user p) stores (by simpa using object.write)
  have frame := frame.copied host same (changes_copy stores (by simpa using by region))
  have keep' := changes_copy stores (by simpa using (fresh.apart objectTaken).symm)
  refine reached ⟨?_, frame, ?_, ?_, ?_, d, data.length, gone, ⟨first, last, edge, le_refl _,
    small, wrap, own, .inr ⟨some, nonzero, ?_⟩, written.copied keep'⟩, ?_, gone_, .inr fresh⟩
  · constructor <;> x_fact
  · x_fact
  · x_fact
  · x_fact
  · rw [(Heap.same stores taken).2.1]
    exact live
  · exact since.after (Since.changes stores taken)
      (by
        simp only [List.mem_singleton, forall_eq]
        exact .inl ⟨_, by simp [readRanges], .refl⟩)

set_option maxRecDepth 65536 in
/-- The old block goes back to the allocator. -/
theorem readFree {q : Nat → Word} (host : Host p lib fs)
    (cover : lib.Covers (heapLibrary (native H))) (site : ReadSite p H r ptr b c old bytes m)
    (h : ReadPlaced p H fs r b c data.length m src u d q heap) (u15 : u 15 = q 15)
    (some : 0 < data.length) (small : data.length ≤ largeLimit) (written : Spells d data heap) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 450#64, q, g, heap, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 262#64) fs (ReadFilled p H fs r b c data m src u)) := by
  have ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, _, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  obtain ⟨regs, frame, q0, q8, q13, q14, q15, vector, cur, since, own, wrap, nonzero, live,
    fresh⟩ := id h
  have ⟨w4, w5, w12, w3, df'⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨first, last, edge, _, room, wrapOld, ownOld, liveOld, _⟩ := vector
  have code' := frame.code .getScriptOp
  have wide : Since H [] (readRanges r b c) data.length m heap := since.parts fun q mem =>
    ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
  x_run code' 488
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine readPublish host site ?_ frame ?_ ?_ ?_ ?_ cur wide (by simp) own wrap some small
      nonzero live fresh written
    · constructor <;> x_fact
    all_goals x_fact
  rcases liveOld with ⟨_, null⟩ | ⟨pos, _, liveOld⟩
  · exact absurd null no
  x_run code' 488
  rw [add_sub_cancel_word]
  have stackHeap := since.owned stackTaken
  have cursorHeap := since.owned cursorTaken
  have blockHeap := vector.taken
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 24)] heap mid ∧
    readLE mid (r 4 - 88#64) 8 = BitVec.ofNat 64 data.length ∧ readLE mid (r 4 - 80#64) 8 = d ∧
    readLE mid (r 4 - 96#64) 8 = 8612751#64) ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨changes, keep8, keep0, ret⟩
  have part : Part (r 4 - 96#64, 24) (r 4 - 4200#64, 4200) := by region
  have more : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have own' : ∀ q ∈ [(r 4 - 96#64, 24)], H.Owned heap q.1 q.2 := by
    simpa using taken_part stackHeap (part.trans more)
  have step : Since H [] [(r 4 - 4200#64, 4200)] 0 heap mid :=
    (Since.changes changes own').parts (by simpa using part)
  have same := changes_frozen (p := user p) changes (by simpa using by region)
  have frame := frame.copied host same (changes_copy changes (by simpa using by region))
  have code := frame.code
  have liveMid : H.block mid b c := by
    rw [(Heap.same changes own').2.1]
    exact liveOld
  have newMid : H.block mid d data.length := by
    rw [(Heap.same changes own').2.1]
    exact live
  have small' : c < 2 ^ 64 := by omega
  x_heap (leads_delete (H := H) (n := c) cover) with w out same2 keeps release
  rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by bv_omega] at release
  have low : Part (r 4 - 4192#64, 4096) (r 4 - 4200#64, 4200) := by region
  have stackIn : ∀ q ∈ [(r 4 - 4200#64, 4200)],
      (∃ s ∈ readRanges r b c, Part q s) ∨ Unused H m q := by
    simp only [List.mem_singleton, forall_eq]
    exact .inl ⟨_, by simp [readRanges], .refl⟩
  have whole := ((wide.trans step (by simp) stackIn).before (Since.release release) (by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨_, by simp [readRanges], low⟩)).less (d := data.length) (by omega)
  have copy {x : Word} {j : Nat} (taken : H.Owned mid x j) (one : Apart (b, c) (x, j))
      (two : Apart (r 4 - 4192#64, 4096) (x, j)) : Copy mid out x x j :=
    keeps_copy release.keeps taken (by simpa using ⟨one, two⟩)
  have stackMid := step.owned stackHeap
  have inner {x : Word} {j : Nat} (part : Part (x, j) (r 4 - 96#64, 104)) : Copy mid out x x j :=
    copy (taken_part stackMid (part.trans (by region)))
      (offBlock.symm.mono_right (part.trans (by region))) (Apart.mono_right (by region) part)
  have frame := frame.copied host same2 (inner (by region))
  have spills := inner (x := r 4 - 88#64) (j := 16) (by region)
  have cur : readLE out (r 7) 8 = src := by
    have one := step.copy cursorHeap (by simpa using offCursor.mono more)
    have two := copy (step.owned cursorHeap) blockCursor (offCursor.mono (low.trans more))
    x_fact
  have offStack := (fresh.apart stackTaken).symm
  have written : Spells d data out := by
    have one := step.copy (Heap.block_owned live) (by simpa using offStack.mono more)
    have two := copy (Heap.block_owned newMid) (fresh.apart vector0.taken).symm
      (offStack.mono (low.trans more))
    exact (written.copied one).copied two
  have ne : d ≠ b := by
    rintro rfl
    refine fresh d ?_ (by
      have := vector0.taken 0 pos
      rwa [word, BitVec.add_zero] at this)
    rw [Hits, BitVec.sub_self]
    exact some
  have code' := frame.code .getScriptOp
  x_run code' 488
  refine readPublish host site ?_ frame ?_ ?_ ?_ ?_ cur whole (by simpa using pos) own wrap some
    small nonzero (release.blocks _ _ newMid ne) fresh written
  · constructor <;> x_fact
  all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain
