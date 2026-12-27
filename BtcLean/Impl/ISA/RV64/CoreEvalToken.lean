import BtcLean.Impl.ISA.RV64.CoreEvalReaderGrow

/-!
  # One token with its payload on RV64

  This joins the two storage cases of GetScriptOp. The caller learns the
  reference token result and where the payload is.

  Checked claims:
  * For any script suffix the call returns the reference result, and the
    vector holds the payload.
  * At most one request is used. The old block is replaced or kept.
  * No other storage of the caller changes, and a new block was free.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell sp back ptr old cur new : Word} {mine rs : List (Word × Nat)}
  {k n i cap cap' : Nat} {g : Nat → Word} {u s : State} {post : State → Prop}
  {bytes prev tail : List UInt8} {op : UInt8}

/-- The old block goes back to the allocator, and the reader returns. -/
theorem replaceBlock (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev (op :: tail) u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) i)
    (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length)
    (filled : Filled H S base sp old ptr new cap mine k u op tail cap' n s)
    (next : ∀ v, CallSite sp g back v →
      HeapTrail H (tokenRanges sp old cap) u.mem v.mem [(new, n)] →
      HeapWork H S base v.mem ((new, n) :: mine) k →
      TokenRead sp ptr new n (op :: tail) v → Served p lib post v) :
    Served p lib post s := by
  have room := frame.room ses
  obtain ⟨⟨before, copied⟩, work2, trail, mid, data, nonnull⟩ := filled
  have finish {t : State} (work3 : HeapWork H S base t.mem ((new, n) :: mine) k)
      (trail3 : HeapTrail H (tokenRanges sp old cap) u.mem t.mem [(new, n)])
      (mid3 : Midway sp old (ptr + word (1 + cap')) cap u t.mem)
      (ready : GetOp.Prepared coreRV64GetOpBase (sp + 312#64) new (tokenArea sp)
        (tokenRegs u) t.mem op n t)
      (data3 : ShaReply.argument t.mem new (word n) = Output.payload (op :: tail)) :
      Served p lib post t := by
    have fitSlots : ∀ o ∈ publishSlots,
        (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by decide
    refine publishToken ses frame h work work3 (h.script trail3.keeps) push fit mid3 ready
      nonnull List.mem_cons_self data3 fun v site keep read => next v site ?_
        (frame.changes work3 keep fitSlots) read
    refine trail3.changes keep (frame.owned work3 fitSlots) fun q mem => ?_
    obtain ⟨z, own, part⟩ := spots_parts (sp := sp) (os := publishSlots) (zs := tokenSlots)
      (by decide) q mem
    exact ⟨z, List.mem_append_left _ (List.mem_append_left _ own), part⟩
  by_cases null : old = 0
  · have none : cap = 0 := h.payload.null.mpr null
    subst none
    obtain ⟨t, path, ready⟩ := GetOp.skipReleaseWithAccess (mode := some p) s
      (Need.some.mpr (ses.code work2 .read).2)
      (Need.some.mpr (room.load 312#64 8 (by decide) (by decide))) copied
      (ses.code work2 .read).1 (mid.header.1.trans null)
    have mem := ready.2.1
    refine .code path (finish (mem ▸ work2) (mem ▸ trail) (mem ▸ mid) (mem ▸ ready)
      (mem ▸ data))
  have cap0 : cap ≠ 0 := fun none => null (h.payload.null.mp none)
  rw [blocks_some cap0, List.singleton_append] at work2
  have work2 := work2.perm (.swap _ _ _)
  have code := ses.code work2 .read
  have mids : ∀ o ∈ midSlots, (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by
    decide
  have spill : ∀ o ∈ spillSlots, (o.1 + BitVec.ofNat 64 65776).toNat + o.2 ≤ 65776 + 1744 := by
    decide
  obtain ⟨pcS, r, mS⟩ := s
  obtain ⟨atTest, held, opcode, size, length, result, -⟩ := copied
  dsimp only at *
  subst atTest
  have top : r 2 = inner sp := held.1
  have vec : r 13 = sp + 312#64 := held.2.2.2.1
  have fields : DataAccess p.readable (r 13) 8 ∧ DataAccess p.readable (r 13 + 16) 8 := by
    rw [vec, BitVec.add_assoc]
    exact ⟨room.load _ 8 (by decide) (by decide), room.load _ 8 (by decide) (by decide)⟩
  obtain ⟨t, path1, pc1, link1, arg1, len1, mem1, kept1⟩ :=
    GetOp.releaseWithAccess (mode := some p) (r := r) (old := old) (cap := cap) code.1
      (Need.some.mpr code.2) (Need.some.mpr (by
        rw [top, inner_eight]
        exact ⟨room.store _ 8 (by decide) (by decide), room.store _ 8 (by decide) (by decide)⟩))
      (Need.some.mpr fields) (by decide)
      (writeApart (top ▸ room.own _ 16 (by decide)) code.2.2) (vec ▸ mid.header.1) null
      (vec ▸ mid.header.2.2)
  rw [top, vec, held.2.2.1] at mem1
  have keep1 : Changes (spots sp spillSlots) mS t.mem := mem1 ▸ spills_changes
  have work3 := frame.changes work2 keep1 spill
  have trail3 := trail.changes keep1 (frame.owned work2 spill) (by
    intro q mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨(sp + 18446744073709547408#64, 4208), by simp [tokenRanges, spots, tokenSlots],
      Part.offsets (by decide)⟩)
  have mid3 := mid.keeps (.changes keep1 (frame.owned work2 spill)) (frame.owned work2 mids)
    (spots_apart (by decide))
  have ownNew : (new, n) ∈ (old, cap) :: (new, n) :: mine := by simp
  have count : n ≤ 4000000 := by
    have := h.small
    rw [List.length_drop] at fit
    simp only [List.length_cons] at this
    omega
  have value : (word n).toNat = n := X86.Counts.value (by omega)
  have data3 : ShaReply.argument t.mem new (word n) = Output.payload (op :: tail) := by
    refine (keep1.argument ?_).trans data
    rw [value]
    exact Clear.apart (r := (new, n)) fun q mem =>
      ((work2.away _ ownNew).mono_right (frame.slots spill q mem)).symm
  have call : Calling (inner sp) t.regs t.mem (HeapService.delete).base
      (coreRV64GetOpBase + 370) t :=
    ⟨pc1.trans (by decide), rfl, link1,
      (kept1 2 (by decide) (by decide) (by decide)).trans top, fun _ _ => rfl⟩
  have oldRange : (old, cap) ∈ tokenRanges sp old cap := by
    simp [tokenRanges, blocks_some cap0]
  have small := h.payload.small
  refine .code path1 (destroyBlock ses (innerFrame frame) (by decide) call
    (by decide) work3 (by omega) trail3
    ⟨(sp + 18446744073709547408#64, 4208), by simp [tokenRanges, spots, tokenSlots], ?_⟩
    ⟨_, List.mem_append_left _ oldRange, .refl⟩ arg1 len1 fun v site keep4 work4 trail4 => ?_)
  · rw [callRange, inner, BitVec.add_assoc]
    exact Part.offsets (by decide)
  have stackCall : ∀ q ∈ [callRange (inner sp)], Part q S :=
    (innerFrame frame).scratch (by decide)
  have mid4 := mid3.keeps keep4 (frame.owned work3 mids) (by
    intro q mem z mem'
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (work3.away _ List.mem_cons_self).mono_right (frame.slots mids z mem')
    · obtain rfl := List.mem_singleton.mp mem
      rw [callRange, inner, BitVec.add_assoc]
      exact spots_apart (os := [(_, 4096)]) (by decide) _ List.mem_cons_self z mem')
  have data4 : ShaReply.argument v.mem new (word n) = Output.payload (op :: tail) := by
    refine (keep4.argument (value.symm ▸ Heap.block_owned (work3.live _ ownNew)) ?_).trans data3
    rw [value]
    refine Clear.apart (r := (new, n)) fun q mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (List.pairwise_cons.mp work3.apart).1 _ List.mem_cons_self
    · exact ((work3.away _ ownNew).mono_right (stackCall q mem)).symm
  have link4 {o : Word} (fits : (o + BitVec.ofNat 64 65776).toNat + 8 ≤ 65776 + 1744)
      (far : SlotsApart (18446744073709547408#64, 4096) (o, 8)) :
      readLE v.mem (sp + o) 8 = readLE t.mem (sp + o) 8 := by
    have part := frame.slot o 8 fits
    refine keep4.read (work3.owned ⟨S, List.mem_cons_self, part⟩)
      (Clear.apart (r := (sp + o, 8)) fun q mem => ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (work3.away _ List.mem_cons_self).mono_right part
    · obtain rfl := List.mem_singleton.mp mem
      rw [callRange, inner, BitVec.add_assoc]
      exact far.spots
  have code4 := ses.code work4 .read
  have calls (j : Nat) (mem : j ∈ CoreSha.saved) : t.regs j = r j :=
    kept1 j (by rintro rfl; simp [CoreSha.saved] at mem)
      (by rintro rfl; simp [CoreSha.saved] at mem) (by rintro rfl; simp [CoreSha.saved] at mem)
  have same (j : Nat) (mem : j ∈ CoreSha.saved) : v.regs j = r j :=
    (site.kept j mem).trans (calls j mem)
  have regs4 := held_back held calls site
  have hdr4 := (link4 (by decide) (by decide)).trans (spills_read mem1).1
  have dst4 := (link4 (by decide) (by decide)).trans (spills_read mem1).2
  have op4 := (same 19 (by decide)).trans opcode
  have size4 := (same 20 (by decide)).trans size
  have len4 := (same 21 (by decide)).trans length
  have data5 := (same 22 (by decide)).trans result
  have pc4 := site.pc
  obtain ⟨pcV, rV, mV⟩ := v
  dsimp only at *
  subst pc4
  obtain ⟨w, path2, ready⟩ := GetOp.afterReleaseWithAccess (mode := some p)
    (base := coreRV64GetOpBase) (w := tokenArea sp) (vec := sp + 312#64) (op := op) (n := n)
    (fresh := new) code4.1 (Need.some.mpr code4.2)
    (Need.some.mpr ⟨room.load _ 8 (by decide) (by decide), by
      rw [tokenArea, inner_eight]
      exact room.load _ 8 (by decide) (by decide)⟩)
    regs4 (by rw [tokenArea, inner_eight]; exact dst4) hdr4 op4 size4 len4 data5
  have mem := ready.2.1
  exact .code path2 (finish (mem ▸ work4) (mem ▸ trail4) (mem ▸ mid4) (mem ▸ ready)
    (mem ▸ data4))

/-- One token is read, with its payload. -/
theorem readToken (ses : Session p H lib S base cell) (frame : StackFrame S 65776 1744 sp)
    (h : TokenCall p H sp g m back ptr old cap prev bytes u)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine)
      (k + units (Output.payload bytes).length))
    (next : ∀ v new cap', CallSite sp g back v →
      HeapTrail H (tokenRanges sp old cap) u.mem v.mem (scriptBlocks new cap') →
      HeapWork H S base v.mem (scriptBlocks new cap' ++ mine) k →
      TokenRead sp ptr new cap' bytes v → Served p lib post v) :
    Served p lib post u := by
  by_cases fits : (Output.payload bytes).length ≤ cap
  · refine readFits ses frame h work fits fun v site keep read => ?_
    have inside : ∀ r ∈ tokenRanges sp old cap,
        ∃ q ∈ S :: (scriptBlocks old cap ++ mine), Part r q := by
      intro r mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ⟨S, List.mem_cons_self, frame.slots (os := tokenSlots) (by decide) r mem⟩
      · exact ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ mem), .refl⟩
    have trail := (HeapTrail.start.changes keep (fun r mem => work.owned (inside r mem))
      fun r mem => ⟨r, List.mem_append_left _ mem, .refl⟩).listed fun b mem =>
        List.mem_append_right (spots sp tokenSlots) mem
    exact next v old cap site (List.append_nil (scriptBlocks old cap) ▸ trail)
      (work.changes keep inside).fewer read
  · obtain ⟨s, op, tail, cap', n, path, rfl, len, large⟩ :=
      parseLarge ses frame h work (not_le.mp fits)
    rw [← len] at work
    refine .code path (fillBlock ses frame h work large fun v new filled =>
      replaceBlock ses frame h work large.push large.fit filled
        fun w site keep work2 read => ?_)
    have pos := (work2.usable _ List.mem_cons_self).2
    rw [← blocks_some (ptr := new) (cap := n) (by simp only at pos; omega)] at keep
    refine next w new n site keep ?_ read
    rwa [blocks_some (by simp only at pos; omega)]

end BtcLean.Impl.ISA.RV64.CoreEval
