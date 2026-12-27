import BtcLean.Impl.ISA.RV64.Chain.ReadToken.Ask
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Placed
import BtcLean.Impl.ISA.X86.Chain.ReadToken.Short

/-!
  # The request for a new block in Core's script reader on x86-64

  Checked claims:
  * `readAsk`: data that do not fit the block of the vector get a new block.
  * `ReadPlaced.filled`: stores to the new block keep all other facts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ByteVector BytesAt Since Unused add_sub_cancel_word changes_copy
  changes_frozen ends_apart fixed_copy room_fewer sext_word taken_part unused_grant)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r u : Nat → Word}
  {g : Flags} {ptr b src d : Word} {c n : Nat} {old bytes data : List UInt8} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The request for a new block. -/
theorem readAsk (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (site : ReadSite p H r ptr b c old bytes m) (frame : ReadFrame p fs r m heap)
    (regs : ReadRegs r u)
    (since : Since H [] [(r 7, 8), (r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)] 0 m heap)
    (vector : ByteVector (user p) H (r 1) [] b c heap) (cur : readLE heap (r 7) 8 = src)
    (u13 : u 13 = src) (u1 : u 1 = BitVec.ofNat 64 n) (u15 : u 15 = BitVec.ofNat 64 n)
    (long : c < n) (limit : n ≤ largeLimit) (room : ∃ k, H.room m (k + n)) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 165#64, u, g, heap, fs⟩
      (Reached (coreAMD64GetScriptOpBase + 432#64) fs fun q out => ∃ d,
        ReadPlaced p H fs r b c n m src u d q out ∧ q 2 = 0#64) := by
  have ⟨link, df, stack, top, stackTaken, cursor, cursorTaken, opcode, opcodeTaken, object,
    objectTaken, text, small, vector0, offCursor, offOpcode, offObject, offBlock, one, two, three,
    blockCursor, blockOpcode, blockObject, at_, stop⟩ := site
  have ⟨u4, u5, u12, u3, df'⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨first, last, edge, _, _, wrap, own, live, _⟩ := vector
  have limit' : n < 2 ^ 28 + 1 := Nat.lt_succ_of_le limit
  have pos : 0 < n := by omega
  have code' := frame.code .getScriptOp
  x_run code' 262 384 570
  rw [add_sub_cancel_word, sext_word (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun _ => ?_) fun no => absurd long no
  x_run code' 262 570
  rw [narrow_ofNat, toInt_small32 (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code' 262 570
  have stackHeap := since.owned stackTaken
  have objectHeap := since.owned objectTaken
  have cursorHeap := since.owned cursorTaken
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 24)] heap mid ∧
    readLE mid (r 4 - 88#64) 8 = BitVec.ofNat 64 n ∧
    readLE mid (r 4 - 80#64) 8 = src + BitVec.ofNat 64 n ∧
    readLE mid (r 4 - 96#64) 8 = 8612681#64)
    ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨changes, keep8, keep6, ret⟩
  have part : Part (r 4 - 96#64, 24) (r 4 - 4200#64, 4200) := by region
  have wide : Part (r 4 - 4200#64, 4200) (r 4 - 4200#64, 4208) := .head (by decide)
  have first' : Since H [] [(r 4 - 4200#64, 4200)] 0 heap mid :=
    (Since.changes changes (by simpa using taken_part stackHeap (part.trans wide))).parts
      (by simpa using part)
  have same := changes_frozen (p := user p) changes (by simpa using by region)
  have frame := frame.copied host same (changes_copy changes (by simpa using by region))
  have vector := vector.moved first' objectHeap (by simpa using offObject.mono wide)
    (by simpa using offBlock.mono wide)
  have cur : readLE mid (r 7) 8 = src := by
    have := first'.copy cursorHeap (by simpa using offCursor.mono wide)
    x_fact
  have code := frame.code
  have room' : ∃ k, H.room mid (k + units n) := by
    obtain ⟨k, all⟩ := room
    refine ⟨k, first'.room _ (since.room _ ?_)⟩
    refine room_fewer (n := n - units n) ?_
    have := RV64.Chain.units_le pos
    rw [show k + units n + 0 + 0 + (n - units n) = k + n by omega]
    exact all
  x_heap (leads_new (H := H) (n := n) cover) with q out same2 keeps grant
  rw [show r 4 + 18446744073709547424#64 = r 4 - 4192#64 by bv_omega] at grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have low : Part (r 4 - 4192#64, 4096) (r 4 - 4200#64, 4200) := by region
  have second : Since H [] [(r 4 - 4200#64, 4200)] n mid out :=
    ((Since.grant grant).parts (by simpa using low)).less (RV64.Chain.units_le pos)
  have stackMid := first'.owned stackHeap
  have still : ∀ {x : Word} {j : Nat}, Part (x, j) (r 4 - 96#64, 104) → Copy mid out x x j :=
    fun {x j} inside => (Since.grant grant).copy (taken_part stackMid
      (inside.trans (by region))) (by
        simpa using Apart.mono_right (by region) inside)
  have frame := frame.copied host same2 (still (by region))
  have spills := still (x := r 4 - 88#64) (j := 16) (by region)
  have vector := vector.moved second (first'.owned objectHeap) (by simpa using offObject.mono wide)
    (by simpa using offBlock.mono wide)
  have cur : readLE out (r 7) 8 = src := by
    have := second.copy (first'.owned cursorHeap) (by simpa using offCursor.mono wide)
    x_fact
  have code' := frame.code .getScriptOp
  x_run code' 432
  refine leads_branch (fun yes => absurd yes.symm (ends_apart pos (by omega))) fun _ => ?_
  have inside : ∀ q ∈ [(r 4 - 4200#64, 4200)],
      (∃ s ∈ [(r 7, 8), (r 2, 4), (r 1, 24), (r 4 - 4200#64, 4200)], Part q s) ∨
        Unused H m q := by
    simp only [List.mem_singleton, forall_eq]
    exact .inl ⟨_, by simp, .refl⟩
  have whole := ((since.trans first' (by simp) inside).trans second (by simp) inside).less
    (d := n) (by omega)
  have fresh := (unused_grant grant).since (since.trans first' (by simp) inside)
  x_run code' 432
  refine reached ⟨d, ⟨?_, frame, ?_, ?_, ?_, ?_, ?_, vector, ?_, whole, ⟨⟨Nat.mod_one _,
    ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).1⟩⟩,
    ⟨grant.fits.le, fun i lt => (H.usable mid _ (grant.fresh i lt)).2⟩⟩, grant.fits,
    grant.nonzero, grant.live, fresh⟩, ?_⟩
  · constructor <;> x_fact
  all_goals try x_fact

/-- The stores to the new block leave everything else as it was. -/
theorem ReadPlaced.filled {i : Nat} {q w : Nat → Word} {out : Memory} (host : Host p lib fs)
    (site : ReadSite p H r ptr b c old bytes m) (h : ReadPlaced p H fs r b c n m src u d q heap)
    (stores : Changes [(d, n)] heap out)
    (now : Copying 2 15 13 0 [3, 4, 5, 8, 12, 14] src d n q i w) :
    ReadPlaced p H fs r b c n m src u d w out := by
  obtain ⟨⟨u4, u5, u12, u3, _⟩, frame, q0, q8, q13, q14, q15, vector, cursor, since, own, wrap,
    nonzero, live, fresh⟩ := id h
  obtain ⟨_, w15, w13, w0, df, kept⟩ := now
  have taken : ∀ q ∈ [(d, n)], H.Owned heap q.1 q.2 := by simpa using Heap.block_owned live
  have same := changes_frozen (p := user p) stores (by simpa using own.write)
  have step := Since.changes stores taken
  have offStack := h.away site.stackTaken
  have copy := step.copy (since.owned site.cursorTaken) (by simpa using h.away site.cursorTaken)
  refine ⟨⟨?_, ?_, ?_, ?_, df⟩, frame.copied host same
    (changes_copy stores (by simpa using offStack.mono_right (by region))), w0, ?_, w13, ?_, w15,
    vector.moved step (since.owned site.objectTaken) (by simpa using h.away site.objectTaken)
      (by simpa using h.away site.vector.taken), ?_,
    since.trans step (by simp) (by simpa using .inr fresh), own, wrap, nonzero, ?_, fresh⟩
  · exact (kept 4 (by decide)).trans u4
  · exact (kept 5 (by decide)).trans u5
  · exact (kept 12 (by decide)).trans u12
  · exact (kept 3 (by decide)).trans u3
  · exact (kept 8 (by decide)).trans q8
  · exact (kept 14 (by decide)).trans q14
  · x_fact
  · rw [(Heap.same stores taken).2.1]
    exact live

end BtcLean.Impl.ISA.X86.Chain
