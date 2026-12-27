import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Placed
import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Short

/-!
  # The request for a new block in Core's script reader

  Checked claims:
  * `readAsk`: data that do not fit the block of the vector get a new block.
  * `ReadPlaced.filled`: stores to the new block keep all other facts.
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

/-- A request takes at most one unit of the room for each byte. -/
theorem units_le {n : Nat} (some : 0 < n) : units n ≤ n := by
  unfold units
  omega

set_option maxRecDepth 65536 in
/-- The request for a new block. -/
theorem readAsk {src : Word} {n : Nat} (cover : lib.Covers (heapLibrary H))
    (site : ReadSite p H r ptr b c old bytes m) (saved : ReadSaved p lib cell r heap)
    (regs : ReadRegs cell r u)
    (since : Since H [] [(r 10, 8), (r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)] 0 m heap)
    (vector : ByteVector p H (r 13) [] b c heap) (cur : readLE heap (r 10) 8 = src)
    (u9 : u 9 = src) (u14 : u 14 = BitVec.ofNat 64 n) (u20 : u 20 = BitVec.ofNat 64 n)
    (long : c < n) (limit : n ≤ largeLimit) (room : ∃ k, H.room m (k + n)) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 118#64, u, heap⟩
      (Reached (coreRV64GetScriptOpBase + 334#64) fun q out => ∃ d,
        ReadPlaced p lib H cell r b c n m u d q out ∧ q 9 = src ∧ q 15 = d ∧
        q 11 = d + BitVec.ofNat 64 n) := by
  obtain ⟨link, stack, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object, objectTaken,
    text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three, blockCursor,
    blockOpcode, blockObject, at_, stop⟩ := site
  obtain ⟨u2, u8, u12, u13, u18, kept⟩ := id regs
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id saved.host
  obtain ⟨first, last, edge, _, _, wrap, own, live, _⟩ := id vector
  have limit' : n < 2 ^ 28 + 1 := Nat.lt_succ_of_le limit
  have pos : 0 < n := by omega
  have code' := saved.code .getScriptOp
  rv_run code' 182 300 334
  rw [add_sub_cancel_word, toNat_small (by omega), toNat_small (by omega), sext_word (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd long no
  rv_run code' 182 300 334
  rw [toInt_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  rv_run code' 182 300 334
  have codeAt := fun _ : Unit => saved.code
  have stackHeap := since.owned stackTaken
  have objectHeap := since.owned objectTaken
  have cursorHeap := since.owned cursorTaken
  have blockHeap := vector.taken
  refine leads_pause (known := fun mid => Changes [(r 2 - 112#64, 16)] heap mid ∧
    readLE mid (r 2 - 112#64) 8 = r 12 ∧ readLE mid (r 2 - 104#64) 8 = r 13)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨changes, keep12, keep13⟩
  have part : Part (r 2 - 112#64, 16) (r 2 - 4208#64, 4208) := by region
  have first' : Since H [] [(r 2 - 4208#64, 4208)] 0 heap mid :=
    (Since.changes changes (by simpa using taken_part stackHeap part)).parts (by simpa using part)
  have same := changes_frozen (p := p) changes (by simpa using by region)
  have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
    (changes_copy changes (by simpa using by region)) (fixed_copy same guardFixed)
  have vector := vector.moved first' objectHeap (by simpa using offObject) (by simpa using offBlock)
  have cur : readLE mid (r 10) 8 = src := by
    have := first'.copy cursorHeap (by simpa using offCursor)
    rv_fact
  have code := saved.code
  have host := saved.host
  have room' : ∃ k, H.room mid (k + units n) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, first'.room _ (since.room _ ?_)⟩
    refine room_fewer (n := n - units n) ?_
    have := units_le pos
    rw [show k + units n + 0 + 0 + (n - units n) = k + n by omega]
    exact all
  rv_heap (leads_new (n := n) cover) with q out same keeps _
  have grant : H.Grant [(r 2 - 112#64 - 4096#64, 4096)] mid out n (q 10) := by
    assumption
  rw [show r 2 - 112#64 - 4096#64 = r 2 - 4208#64 by rw [BitVec.sub_sub]; rfl] at grant
  obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
  rw [q10] at grant
  have low : Part (r 2 - 4208#64, 4096) (r 2 - 4208#64, 4208) := .head (by decide)
  have second : Since H [] [(r 2 - 4208#64, 4208)] n mid out :=
    ((Since.grant grant).parts (by simpa using low)).less (units_le pos)
  have stackMid := first'.owned stackHeap
  have frame : ∀ {x : Word} {j : Nat}, Part (x, j) (r 2 - 112#64, 112) → Copy mid out x x j :=
    fun {x j} inside => (Since.grant grant).copy (taken_part stackMid
      (inside.trans (by region))) (by
        simpa using Apart.mono_right (by region) inside)
  have saved := saved.copied (by assumption) (by assumption) (frame (by region))
    (fixed_copy same guardFixed)
  have top := frame (x := r 2 - 112#64) (j := 16) (by region)
  have vector := vector.moved second (first'.owned objectHeap) (by simpa using offObject)
    (by simpa using offBlock)
  have cur : readLE out (r 10) 8 = src := by
    have := second.copy (first'.owned cursorHeap) (by simpa using offCursor)
    rv_fact
  have code' := saved.code .getScriptOp
  rv_run code' 182 300 334
  refine leads_branch (fun yes => absurd yes.symm (ends_apart pos (by omega))) fun _ => ?_
  have inside : ∀ q ∈ [(r 2 - 4208#64, 4208)],
      (∃ s ∈ [(r 10, 8), (r 12, 4), (r 13, 24), (r 2 - 4208#64, 4208)], Part q s) ∨
        Unused H m q := by
    simp only [List.mem_singleton, forall_eq]
    exact .inl ⟨_, by simp, .refl⟩
  have whole := ((since.trans first' (by simp) inside).trans second (by simp) inside).less
    (d := n) (by omega)
  have fresh := (unused_grant grant).since (since.trans first' (by simp) inside)
  refine reached ⟨d, ⟨?_, saved, ?_, ?_, ?_, ?_, vector, ?_, whole, ⟨⟨Nat.mod_one _,
    ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
    ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩, grant.fits,
    grant.nonzero, grant.live, fresh⟩, ?_, ?_, ?_⟩
  · constructor <;> rv_fact
  all_goals try rv_fact

/-- The stores to the new block leave everything else as it was. -/
theorem ReadPlaced.filled {n : Nat} {q w : Nat → Word} {out : Memory}
    (site : ReadSite p H r ptr b c old bytes m) (h : ReadPlaced p lib H cell r b c n m u d q heap)
    (stores : Changes [(d, n)] heap out) (kept : Keeps loopKept w q) :
    ReadPlaced p lib H cell r b c n m u d w out := by
  obtain ⟨regs, saved, q19, q20, q21, q22, vector, cursor, since, own, wrap, nonzero, live,
    fresh⟩ := id h
  have taken : ∀ q ∈ [(d, n)], H.Owned heap q.1 q.2 := by simpa using Heap.block_owned live
  have same := changes_frozen (p := p) stores (by simpa using own.write)
  have step := Since.changes stores taken
  have stack := site.stack
  have guardFixed := saved.host.guardFixed
  have offStack := h.away site.stackTaken
  have copy := step.copy (since.owned site.cursorTaken) (by simpa using h.away site.cursorTaken)
  refine ⟨?_, saved.copied (saved.host.frozen same) (saved.code.frozen same)
    (changes_copy stores (by simpa using offStack.mono_right (by region)))
    (fixed_copy same guardFixed), ?_, ?_, ?_, ?_, vector.moved step (since.owned site.objectTaken)
    (by simpa using h.away site.objectTaken) (by simpa using h.away site.vector.taken), ?_,
    since.trans step (by simp) (by simpa using .inr fresh), own, wrap, nonzero, ?_, fresh⟩
  · obtain ⟨u2, u8, u12, u13, u18, rest⟩ := regs
    exact ⟨(kept 2 (by decide)).trans u2, (kept 8 (by decide)).trans u8,
      (kept 12 (by decide)).trans u12, (kept 13 (by decide)).trans u13,
      (kept 18 (by decide)).trans u18, fun j mem => (kept j (by revert j; decide)).trans
        (rest j mem)⟩
  · exact (kept 19 (by decide)).trans q19
  · exact (kept 20 (by decide)).trans q20
  · exact (kept 21 (by decide)).trans q21
  · exact (kept 22 (by decide)).trans q22
  · rv_fact
  · rw [(Heap.same stores taken).2.1]
    exact live

end BtcLean.Impl.ISA.RV64.Chain
