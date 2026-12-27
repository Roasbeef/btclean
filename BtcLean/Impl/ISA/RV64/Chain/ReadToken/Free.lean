import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask

/-!
  # The end of the old block in Core's script reader

  Checked claims:
  * `readFree`: after the copy the vector leads to the new block, and the old
    block has gone back to the allocator.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {ptr b cell d : Word} {c e : Nat} {old bytes data : List UInt8} {m mid heap : Memory}
  {gone : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The vector gets the new block. -/
theorem readPublish {w : Nat → Word} (site : ReadSite p H r ptr b c old bytes m)
    (regs : ReadRegs cell r w) (saved : ReadSaved p lib cell r heap) (w19 : w 19 = u 19)
    (w20 : w 20 = u 20) (w21 : w 21 = BitVec.ofNat 64 data.length) (w22 : w 22 = d)
    (cur : readLE heap (r 10) 8 = u 9)
    (since : Since H gone (readRanges r b c) data.length m heap)
    (back : ∀ g ∈ gone, g = (b, c) ∧ 0 < c)
    (own : Owned p.readable p.writable 1 (d, data.length))
    (wrap : d.toNat + data.length < 2 ^ 64) (some : 0 < data.length)
    (small : data.length ≤ largeLimit) (nonzero : d ≠ 0#64)
    (live : H.block heap d data.length) (fresh : Unused H m (d, data.length))
    (written : Written d data data.length heap) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 374#64, w, heap⟩
      (Reached (coreRV64GetScriptOpBase + 182#64) (ReadFilled p lib H cell r b c data m u)) := by
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, _, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site
  obtain ⟨w2, w8, w12, w13, w18, kept⟩ := id regs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  have code' := saved.code .getScriptOp
  have mine : H.Owned heap (r 13) 24 := fun i lt =>
    since.used _ (objectTaken i lt) (outside_iff.mpr fun g mem hit => by
      rw [(back g mem).1] at hit
      exact blockObject _ hit (hits_offset lt))
  have savedAt := fun _ : Unit => saved
  rv_run code' 182
  rw [BitVec.add_comm (BitVec.ofNat 64 data.length) d]
  refine leads_pause (known := fun out => Changes [(r 13, 24)] heap out ∧
    readLE out (r 13) 8 = d ∧ readLE out (r 13 + 8#64) 8 = d + BitVec.ofNat 64 data.length ∧
    readLE out (r 13 + 16#64) 8 = d + BitVec.ofNat 64 data.length)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro out ⟨stores, first, last, edge⟩
  have taken : ∀ q ∈ [(r 13, 24)], H.Owned heap q.1 q.2 := by simpa using mine
  have same := changes_frozen (p := p) stores (by simpa using object.write)
  have saved := (savedAt ()).copied ((savedAt ()).host.frozen same) ((savedAt ()).code.frozen same)
    (changes_copy stores (by simpa using by region)) (fixed_copy same guardFixed)
  have keep' := changes_copy stores (by simpa using (fresh.apart objectTaken).symm)
  refine reached ⟨?_, saved, ?_, ?_, ?_, d, data.length, gone, ⟨first, last, edge, le_refl _,
    small, wrap, own, .inr ⟨some, nonzero, ?_⟩, ?_⟩, ?_, back, .inr fresh⟩
  · constructor <;> rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · rw [(Heap.same stores taken).2.1]
    exact live
  · intro i lt
    rw [keep' i lt]
    exact written i lt lt
  · exact since.after (Since.changes stores taken)
      (by
        simp only [List.mem_singleton, forall_eq]
        exact .inl ⟨_, by simp [readRanges], .refl⟩)

set_option maxRecDepth 65536 in
/-- The old block goes back to the allocator. -/
theorem readFree {q : Nat → Word} (cover : lib.Covers (heapLibrary H))
    (site : ReadSite p H r ptr b c old bytes m)
    (h : ReadPlaced p lib H cell r b c data.length m u d q heap) (u20 : u 20 = q 20)
    (some : 0 < data.length) (small : data.length ≤ largeLimit)
    (written : Written d data data.length heap) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 350#64, q, heap⟩
      (Reached (coreRV64GetScriptOpBase + 182#64) (ReadFilled p lib H cell r b c data m u)) := by
  have site' := site
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, _, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site'
  obtain ⟨regs, saved, q19, q20, q21, q22, vector, cur, since, own, wrap, nonzero, live,
    fresh⟩ := id h
  obtain ⟨w2, w8, w12, w13, w18, kept⟩ := id regs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  obtain ⟨first, last, edge, _, room, wrapOld, ownOld, liveOld, _⟩ := id vector
  have code' := saved.code .getScriptOp
  have wide : Since H [] (readRanges r b c) data.length m heap := since.parts fun q mem =>
    ⟨q, by revert mem; simp [readRanges]; tauto, .refl⟩
  rv_run code' 374
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine readPublish site ?_ saved ?_ ?_ ?_ ?_ cur wide (by simp) own wrap some small nonzero live
      fresh written
    · constructor <;> rv_fact
    all_goals rv_fact
  rcases liveOld with ⟨_, null⟩ | ⟨pos, _, liveOld⟩
  · exact absurd null no
  rv_run code' 374
  rw [add_sub_cancel_word]
  have codeAt := fun _ : Unit => saved.code
  have stackHeap := since.owned stackTaken
  have cursorHeap := since.owned cursorTaken
  have blockHeap := vector.taken
  have liveAt := fun _ : Unit => live
  refine leads_pause (known := fun mid => Changes [(r 2 - 112#64, 16)] heap mid ∧
    readLE mid (r 2 - 104#64) 8 = r 12 ∧ readLE mid (r 2 - 112#64) 8 = r 13)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨changes, keep12, keep13⟩
  have part : Part (r 2 - 112#64, 16) (r 2 - 4208#64, 4208) := by region
  have own' : ∀ q ∈ [(r 2 - 112#64, 16)], H.Owned heap q.1 q.2 := by
    simpa using taken_part stackHeap part
  have step : Since H [] [(r 2 - 4208#64, 4208)] 0 heap mid :=
    (Since.changes changes own').parts (by simpa using part)
  have same := changes_frozen (p := p) changes (by simpa using by region)
  have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
    (changes_copy changes (by simpa using by region)) (fixed_copy same guardFixed)
  have code := saved.code
  have host := saved.host
  have liveMid : H.block mid b c := by
    rw [(Heap.same changes own').2.1]
    exact liveOld
  have newMid : H.block mid d data.length := by
    rw [(Heap.same changes own').2.1]
    exact liveAt ()
  have wrap' : c < 2 ^ 64 := by omega
  rv_heap (leads_delete (n := c) cover) with w out same keeps _
  have release : H.Release [(r 2 - 112#64 - 4096#64, 4096)] mid out b c := by
    assumption
  rw [show r 2 - 112#64 - 4096#64 = r 2 - 4208#64 by rw [BitVec.sub_sub]; rfl] at release
  have low : Part (r 2 - 4208#64, 4096) (r 2 - 4208#64, 4208) := .head (by decide)
  have stackIn : ∀ q ∈ [(r 2 - 4208#64, 4208)],
      (∃ s ∈ readRanges r b c, Part q s) ∨ Unused H m q := by
    simp only [List.mem_singleton, forall_eq]
    exact .inl ⟨_, by simp [readRanges], .refl⟩
  have whole := ((wide.trans step (by simp) stackIn).before (Since.release release) (by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨_, by simp [readRanges], low⟩)).less (d := data.length) (by omega)
  have copy {x : Word} {j : Nat} (taken : H.Owned mid x j) (one : Apart (b, c) (x, j))
      (two : Apart (r 2 - 4208#64, 4096) (x, j)) : Copy mid out x x j :=
    keeps_copy release.keeps taken (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨one, two⟩)
  have stackMid := step.owned stackHeap
  have saved := saved.copied (by assumption) (by assumption)
    (copy (taken_part stackMid (by region)) (offBlock.symm.mono_right (by region)) (by region))
    (fixed_copy same guardFixed)
  have frame := copy (x := r 2 - 112#64) (j := 16) (taken_part stackMid (by region))
    (offBlock.symm.mono_right (by region)) (by region)
  have cur : readLE out (r 10) 8 = u 9 := by
    have one := step.copy cursorHeap (by simpa using offCursor)
    have two := copy (step.owned cursorHeap) blockCursor (offCursor.mono low)
    rv_fact
  have offStack := (fresh.apart stackTaken).symm
  have text' : Written d data data.length out := by
    have one := step.copy (Heap.block_owned (liveAt ())) (by simpa using offStack)
    have two := copy (Heap.block_owned newMid) (fresh.apart vector0.taken).symm
      (offStack.mono low)
    intro i lt inside
    rw [two i lt, one i lt]
    exact written i lt inside
  have ne : d ≠ b := by
    rintro rfl
    refine fresh d ?_ (by
      have := vector0.taken 0 pos
      rwa [word, BitVec.add_zero] at this)
    rw [Hits, BitVec.sub_self]
    exact some
  have code' := saved.code .getScriptOp
  rv_run code' 374
  refine readPublish site ?_ saved ?_ ?_ ?_ ?_ cur whole (by simpa using pos) own wrap some small
    nonzero (release.blocks _ _ newMid ne) fresh text'
  · constructor <;> rv_fact
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
