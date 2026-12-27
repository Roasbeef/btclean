import BtcLean.Impl.ISA.X86.InterpreterReaderGrow

/-!
  # One token with its payload

  This joins the two storage cases of GetScriptOp. The caller learns the
  reference token result and where the payload is.

  Checked claims:
  * For any script suffix the call returns the reference result, and the
    vector holds the payload.
  * At most one request is used. The old block is replaced or kept.
  * No other storage of the caller changes, and a new block was free.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp back ptr old cur new : Word} {mine rs : List (Word × Nat)}
  {k n i cap cap' : Nat} {g : Nat → Word} {u s : State} {post : State → Prop}
  {bytes prev tail : List UInt8} {op : UInt8}

/-- The old block goes back to the allocator, and the reader returns. -/
theorem replaceBlock (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev (op :: tail) u) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine) i)
    (push : Payload op tail cap' n) (fit : n ≤ (tail.drop cap').length)
    (filled : Filled H S base sp fs old ptr new cap mine k u op tail cap' n s)
    (next : ∀ v, CallSite sp fs g back v →
      HeapTrail H (tokenRanges sp old cap) u.mem v.mem [(new, n)] →
      HeapWork H S base v.mem ((new, n) :: mine) k →
      TokenRead sp ptr new n (op :: tail) v → Served p lib post v) :
    Served p lib post s := by
  have room := frame.room ses (by decide)
  obtain ⟨⟨before, copied⟩, work2, trail, mid, data, nonnull, df⟩ := filled
  have finish {t : State} (work3 : HeapWork H S base t.mem ((new, n) :: mine) k)
      (trail3 : HeapTrail H (tokenRanges sp old cap) u.mem t.mem [(new, n)])
      (mid3 : Midway sp fs old (ptr + word (1 + cap')) cap u t.mem)
      (ready : GetOp.Prepared coreAMD64GetOpBase (sp + 288#64) new fs (tokenArea sp) t.mem op n t)
      (df3 : t.directionFlag = false)
      (data3 : ShaReply.argument t.mem new (word n) = Output.payload (op :: tail)) :
      Served p lib post t := by
    have fitSlots : ∀ o ∈ publishSlots,
        (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by decide
    refine publishToken ses frame h user work work3 (h.script trail3.keeps) push fit mid3 ready
      nonnull List.mem_cons_self df3 data3 fun v site keep read => next v site ?_
        (frame.changes work3 keep fitSlots) read
    refine trail3.changes keep (frame.owned work3 fitSlots) fun q mem => ?_
    obtain ⟨z, own, part⟩ := spots_parts (sp := sp) (os := publishSlots) (zs := tokenSlots)
      (by decide) q mem
    exact ⟨z, List.mem_append_left _ (List.mem_append_left _ own), part⟩
  by_cases null : old = 0
  · have none : cap = 0 := h.payload.null.mpr null
    subst none
    obtain ⟨-, t, path, ready⟩ := GetOp.skipReleaseWithAccess (mode := some p)
      (Need.some.mpr (ses.code work2 .read).2)
      (Need.some.mpr (room.load 288#64 8 (by decide))) s copied (ses.code work2 .read).1
      (mid.header.1.trans null)
    have mem := ready.2.1
    refine .code path (finish (mem ▸ work2) (mem ▸ trail) (mem ▸ mid) (mem ▸ ready)
      (path.direction.trans df) (mem ▸ data))
  have cap0 : cap ≠ 0 := fun none => null (h.payload.null.mp none)
  rw [blocks_some cap0, List.singleton_append] at work2
  have work2 := work2.perm (.swap _ _ _)
  have code := ses.code work2 .read
  have mids : ∀ o ∈ midSlots, (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by
    decide
  have spill : ∀ o ∈ spillSlots, (o.1 + BitVec.ofNat 64 65760).toNat + o.2 ≤ 65760 + 1856 := by
    decide
  obtain ⟨pcS, r, f, mS, seg⟩ := s
  obtain ⟨atTest, held, fsEq, opcode, size, length, result, -⟩ := copied
  dsimp only at *
  subst atTest fsEq
  have r4 : r 4 = inner sp := held.1
  have r3 : r 3 = sp + 288#64 := held.2.2.2
  have below : inner sp - 8 = sp + 18446744073709551512#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have eight : inner sp + 8 = sp + 18446744073709551528#64 := by rw [BitVec.add_assoc]; rfl
  have stack := room.store 18446744073709551520#64 16 (by decide)
  obtain ⟨-, t, path1, pc1, top1, arg1, len1, tls1, mem1, kept1⟩ :=
    GetOp.releaseWithAccess (mode := some p) (fs := seg) (r := r) (old := old) (cap := cap)
      (Need.some.mpr code.2) (Need.some.mpr (by decide))
      (Need.some.mpr (by
        rw [r4, below]
        exact ⟨stack, room.store 18446744073709551512#64 8 (by decide)⟩))
      (Need.some.mpr (r3 ▸ room.load 288#64 24 (by decide))) f code.1
      (r4 ▸ stack.apart code.2) (r3 ▸ mid.header.1) null (r3 ▸ mid.header.2.2)
  rw [r4] at top1 mem1
  have keep1 : Changes (spots sp spillSlots) mS t.mem := mem1 ▸ spills_changes
  have work3 := frame.changes work2 keep1 spill
  have trail3 := trail.changes keep1 (frame.owned work2 spill) (by
    intro q mem
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    obtain rfl := List.mem_singleton.mp own
    exact ⟨(sp + 18446744073709547416#64, 4200), by simp [tokenRanges, spots, tokenSlots],
      Part.offsets (by decide)⟩)
  have mid3 := mid.keeps (.changes keep1 (frame.owned work2 spill)) (frame.owned work2 mids)
    (spots_apart (by decide))
  have ownNew : (new, n) ∈ (old, cap) :: (new, n) :: mine := by simp
  have count : n ≤ 4000000 := by
    have := h.small
    rw [List.length_drop] at fit
    simp only [List.length_cons] at this
    omega
  have value : (word n).toNat = n := Counts.value (by omega)
  have data3 : ShaReply.argument t.mem new (word n) = Output.payload (op :: tail) := by
    refine (keep1.argument ?_).trans data
    rw [value]
    exact Clear.apart (r := (new, n)) fun q mem =>
      ((work2.away _ ownNew).mono_right (frame.slots spill q mem)).symm
  have call : Calling (inner sp) seg t.regs _ (HeapService.delete).base
      (coreAMD64GetOpBase + 479) t :=
    ⟨pc1.trans (by decide), tls1, mem1, top1, fun _ _ => rfl⟩
  have oldRange : (old, cap) ∈ tokenRanges sp old cap := by
    simp [tokenRanges, blocks_some cap0]
  have small := h.payload.small
  refine .code path1 (destroyBlock ses (innerFrame frame) (by decide) (by decide) call
    (path1.direction.trans df) (by decide) work3 (by omega) trail3
    ⟨(sp + 18446744073709547416#64, 4200), by simp [tokenRanges, spots, tokenSlots], ?_⟩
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
  have link4 {o : Word} (fits : (o + BitVec.ofNat 64 65760).toNat + 8 ≤ 65760 + 1856)
      (far : SlotsApart (18446744073709547416#64, 4096) (o, 8)) :
      readLE v.mem (sp + o) 8 = readLE t.mem (sp + o) 8 := by
    have part := frame.slot o 8 fits
    refine keep4.read (work3.owned ⟨S, List.mem_cons_self, part⟩)
      (Clear.apart (r := (sp + o, 8)) fun q mem => ?_)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (work3.away _ List.mem_cons_self).mono_right part
    · obtain rfl := List.mem_singleton.mp mem
      rw [callRange, inner, BitVec.add_assoc]
      exact far.spots
  rw [eight, below] at mem1
  have saved := site.kept
  rw [calleeSaved_all] at saved
  obtain ⟨s3, s5, s12, s13, s14, s15⟩ := saved
  have code4 := ses.code work4 .read
  have len4 : readLE v.mem (inner sp) 8 = word n := by
    rw [link4 (by decide) (by decide), mem1, StackReads.skip _ _ (by decide), StackReads.eight,
      length]
  have ptr4 : readLE v.mem (inner sp + 8) 8 = new := by
    rw [eight, link4 (by decide) (by decide), mem1, StackReads.skip _ _ (by decide),
      StackReads.skip _ _ (by decide), StackReads.eight, result]
  have regs4 : GetOp.HeldAt (sp + 288#64) (tokenArea sp) v.regs :=
    ⟨site.top, by rw [s5, kept1 5 (by decide) (by decide) (by decide)]; exact held.2.1,
      by rw [s12, kept1 12 (by decide) (by decide) (by decide)]; exact held.2.2.1,
      by rw [s3, kept1 3 (by decide) (by decide) (by decide)]; exact held.2.2.2⟩
  have op4 : v.regs 14 = word op.toNat := by
    rw [s14, kept1 14 (by decide) (by decide) (by decide), opcode]
  have size4 : v.regs 15 = word n := by
    rw [s15, kept1 15 (by decide) (by decide) (by decide), size]
  have df4 := site.direction
  have pc4 := site.pc
  have tls4 := site.tls
  obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
  dsimp only at *
  subst pc4 tls4
  have read := room.load 18446744073709551520#64 16 (by decide)
  obtain ⟨-, w, path2, ready⟩ := GetOp.afterReleaseWithAccess (mode := some p)
    (base := coreAMD64GetOpBase) (w := tokenArea sp) (vec := sp + 288#64) (op := op) (n := n)
    (fresh := new) (fs := fsV) (Need.some.mpr code4.2) (Need.some.mpr read) fV code4.1 regs4 op4
    size4 len4 ptr4
  have mem := ready.2.1
  exact .code path2 (finish (mem ▸ work4) (mem ▸ trail4) (mem ▸ mid4) (mem ▸ ready)
    (path2.direction.trans df4) (mem ▸ data4))

/-- One token is read, with its payload. -/
theorem readToken (ses : Session p H lib S base fs) (frame : StackFrame S 65760 1856 sp)
    (h : TokenCall p H fs sp g m back ptr old cap prev bytes u) (user : back.toNat < 2 ^ 47)
    (work : HeapWork H S base u.mem (scriptBlocks old cap ++ mine)
      (k + units (Output.payload bytes).length))
    (next : ∀ v new cap', CallSite sp fs g back v →
      HeapTrail H (tokenRanges sp old cap) u.mem v.mem (scriptBlocks new cap') →
      HeapWork H S base v.mem (scriptBlocks new cap' ++ mine) k →
      TokenRead sp ptr new cap' bytes v → Served p lib post v) :
    Served p lib post u := by
  by_cases fits : (Output.payload bytes).length ≤ cap
  · refine readFits ses frame h user work fits fun v site keep read => ?_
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
      replaceBlock ses frame h user work large.push large.fit filled
        fun w site keep work2 read => ?_)
    have pos := (work2.usable _ List.mem_cons_self).2
    rw [← blocks_some (ptr := new) (cap := n) (by simp only at pos; omega)] at keep
    refine next w new n site keep ?_ read
    rwa [blocks_some (by simp only at pos; omega)]

end BtcLean.Impl.ISA.X86.Interpreter
