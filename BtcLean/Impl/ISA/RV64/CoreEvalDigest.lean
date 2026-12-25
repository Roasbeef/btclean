import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.RV64.CoreEvalAppend
import BtcLean.Impl.ISA.RV64.CoreEvalHashCall
import BtcLean.Impl.ISA.RV64.CoreEvalHashCode
import BtcLean.Impl.ISA.RV64.CoreEvalTemp

/-!
  # The digests of HASH160 on RV64

  Both contexts and the inner digest are slots of the frame. The result
  goes to the block of a temporary vector.

  Checked claims:
  * `hashDigest`: the temporary vector ends up with the HASH160 of the top
    element.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out b pc back : Word} {E : EvalCall}
  {mine os : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {row : StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The slots that the digests use. -/
def digestSlots : List (Word × Nat) :=
  [(18446744073709547520#64, 4096), (1152#64, 96), (1352#64, 104), (1560#64, 32)]

/-- The storage while the digests run: the state and the result vector. -/
def Digesting (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat) (old : Word)
    (room : Nat) (last : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow) (b : Word)
    (bytes : List UInt8) : Prop :=
  Stage H S base start E mine k m n old room last out cap rows [(b, 20)] ∧
    ByteVector m (E.sp + 816#64) b 20 bytes ∧ bytes.length = 20

/-- Steps in the slots of the digests keep both. -/
private theorem Digesting.keep
    (h : Digesting p H S base start E mine k m n old room last out cap rows b bytes)
    (fixed : EvalFixed p H lib S base start cell E)
    (keep : Changes (spots E.sp digestSlots) m heap) :
    Digesting p H S base start E mine k heap n old room last out cap rows b bytes :=
  ⟨h.1.changes fixed keep (by decide) (by decide),
    h.1.vectorSlots fixed h.2.1 (by decide) (by simp [scriptBlocks])
      (.changes keep (fixed.frame.owned h.1.work (by decide))) (by decide) (by decide), h.2.2⟩

/-- One slot is in the list. -/
private theorem slotIn {o : Word} {j : Nat} (mem : (o, j) ∈ digestSlots) :
    ∃ q ∈ spots E.sp digestSlots, Part (E.sp + o, j) q :=
  ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, .refl⟩

/-- The slots that a hash function may change are in the list. -/
private theorem serviceKeep (top : u.regs 2 = E.sp) {j : Nat} {o : Word}
    (mem : (o, j) ∈ digestSlots)
    (keep : Changes [(u.regs 2 - 4096, 4096), (E.sp + o, j)] m heap) :
    Changes (spots E.sp digestSlots) m heap := by
  refine keep.parts ?_
  rw [lowest top]
  exact List.forall_mem_cons.mpr ⟨slotIn (by decide), List.forall_mem_singleton.mpr (slotIn mem)⟩

/-- What follows the digests. -/
private def Hashed (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall) (mine : List (Word × Nat)) (k n : Nat)
    (old : Word) (room : Nat) (last : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow)
    (b : Word) (bytes : List UInt8) : Prop :=
  ∀ v, EvalSite E (evalEntry + 1812) v →
    Digesting p H S base start E mine k v.mem n old room last out cap rows b bytes →
    Served p lib post v

/-- The final hash is written. -/
private theorem digestLast (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite E (evalEntry + 13064) u) (dst : u.regs 25 = b)
    (ctx : u.regs 10 = E.sp + 1152#64) {msg : List UInt8}
    (data : Core.Ripemd.Buffered u.mem (E.sp + 1152#64) msg)
    (next : Hashed p H lib post S base start E mine k n old room last out cap rows b
      (Ripemd160.ripemd160 msg)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  obtain ⟨w, path, same, hold, pc, link, obj, dst'⟩ := hashLast linked site.hold
  rw [← site.pc] at path
  rw [ctx] at obj
  rw [dst] at dst'
  rw [← same] at h data
  have top := hold.all.1
  have write : Span p.writable b 20 := fixed.ses.writable h.1.work (r := (b, 20))
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [stageBlocks])), .refl⟩
  have away := h.1.tempAway (r := (b, 20)) (List.mem_singleton_self _)
  have gap : DisjointRead (E.sp + 1152#64) 96 b 20 :=
    (away.symm.mono (fixed.frame.slot 1152#64 96 (by decide))).reads
  refine .code path (h.1.ripemd (s := .finalize) cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩
    (by decide) obj ⟨⟨dst' ▸ write, dst' ▸ belowBlock top fixed away.symm⟩, obj ▸ dst' ▸ gap⟩
    fun v siteV keep effect => ?_)
  have hash := effect msg (obj.symm ▸ data)
  rw [dst'] at hash
  have keep' : Changes ((b, 20) :: spots E.sp digestSlots) w.mem v.mem := by
    refine keep.parts ?_
    simp only [CoreRipemd.Service.writes, lowest top, obj, dst', List.forall_mem_cons]
    obtain ⟨q1, m1, p1⟩ := slotIn (E := E) (o := 18446744073709547520#64) (j := 4096) (by decide)
    obtain ⟨q2, m2, p2⟩ := slotIn (E := E) (o := 1152#64) (j := 96) (by decide)
    exact ⟨⟨q1, List.mem_cons_of_mem _ m1, p1⟩, ⟨q2, List.mem_cons_of_mem _ m2, p2⟩,
      ⟨_, List.mem_cons_self, .refl⟩, nofun⟩
  have clear : Clear ((b, 20) :: spots E.sp digestSlots) (E.sp + 816#64) 24 :=
    Clear.apart (r := (E.sp + 816#64, 24)) (List.forall_mem_cons.mpr
      ⟨away.mono_right (fixed.frame.slot 816#64 24 (by decide)),
        fun q mem => spots_apart (os := digestSlots) (zs := [(816#64, 24)]) (by decide) q mem _
          (List.mem_singleton_self _)⟩)
  have clear0 := clear.field 0 8 (by decide)
  rw [show E.sp + 816#64 + BitVec.ofNat 64 0 = E.sp + 816#64 by simp] at clear0
  have size := Ripemd160.ripemd160_length msg
  obtain ⟨stage, vector, len⟩ := h
  have end_ := (keep'.read (clear.field 8 8 (by decide))).trans vector.last
  rw [len, ← size] at end_
  have holdV := hold.back siteV
  obtain ⟨z, path, same, holdZ, pcZ⟩ := hashDone (r := v.regs)
    (fixed.linked.work fixed.ses (stage.fill fixed keep' (by decide) (by decide)).work) holdV
  rw [← siteV.pc] at path
  exact .code path (next z ⟨pcZ, holdZ⟩ (same.symm ▸
    ⟨stage.fill fixed keep' (by decide) (by decide), ⟨(keep'.read clear0).trans vector.first, end_,
      (keep'.read (clear.field 16 8 (by decide))).trans vector.stop, size.le, by decide,
      vector.null, by rw [size]; exact hash⟩, size⟩))

/-- The digest goes to the RIPEMD-160 context. -/
private theorem digestFeed (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite E (evalEntry + 13052) u)
    (regs : Regs [(8, E.sp + 1152#64), (20, E.sp + 1560#64), (25, b)] u.regs) {msg : List UInt8}
    (init : Core.Ripemd.Initial u.mem (E.sp + 1152#64))
    (data : ShaReply.argument u.mem (E.sp + 1560#64) 32 = msg)
    (next : Hashed p H lib post S base start E mine k n old room last out cap rows b
      (Ripemd160.ripemd160 msg)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, r25, -⟩ := regs
  obtain ⟨w, path, same, hold, dst, pc, link, obj, src, count⟩ := hashFeed linked site.hold
  rw [← site.pc] at path
  rw [r8] at obj
  rw [r20] at src
  rw [r25] at dst
  rw [← same] at h data init
  have top := hold.all.1
  refine .code path (h.1.ripemd (s := .write) cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩
    (by decide) obj ⟨obj.symm ▸ init, count, ⟨?_, ?_⟩, ?_⟩ fun v siteV keep effect => ?_)
  · rw [src]
    exact room'.span _ _ (by decide)
  · rw [src]
    exact belowSlot top (by decide)
  · rw [src, obj]
    exact (SlotsApart.spots (r := (1152#64, 96)) (s := (1560#64, 32)) (by decide)).reads
  obtain ⟨full, r10⟩ := effect
  rw [obj, src, data] at full
  simp only [CoreRipemd.Service.writes, obj] at keep
  exact digestLast cover fixed (h.keep fixed (serviceKeep top (by decide) keep))
    ⟨siteV.pc, hold.back siteV⟩ ((siteV.kept 25 (by simp [saved])).trans dst) (r10.trans obj) full
    next

/-- The RIPEMD-160 context is constructed. -/
private theorem digestSecond (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite E (evalEntry + 13042) u)
    (regs : Regs [(20, E.sp + 1560#64), (25, b)] u.regs) {msg : List UInt8}
    (data : ShaReply.argument u.mem (E.sp + 1560#64) 32 = msg)
    (next : Hashed p H lib post S base start E mine k n old room last out cap rows b
      (Ripemd160.ripemd160 msg)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r20, r25, -⟩ := regs
  obtain ⟨w, path, same, hold, regs, pc, link, obj⟩ := hashSecond linked site.hold
  rw [← site.pc] at path
  rw [r20, r25] at regs
  rw [← same] at h data
  have top := hold.all.1
  refine .code path (h.1.ripemd (s := .construct) cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩
    (by decide) obj trivial fun v siteV keep init => ?_)
  simp only [CoreRipemd.Service.writes, obj, lowest top] at keep
  have clear : Clear (spots E.sp [(18446744073709547520#64, 4096), (1152#64, 96)])
      (E.sp + 1560#64) 32 :=
    Clear.apart (r := (E.sp + 1560#64, 32)) fun q mem =>
      spots_apart (zs := [(1560#64, 32)]) (by decide) q mem _ (List.mem_singleton_self _)
  exact digestFeed cover fixed (h.keep fixed (serviceKeep (u := w) top (o := 1152#64) (j := 96)
    (by decide) (by rw [lowest top]; exact keep))) ⟨siteV.pc, hold.back siteV⟩
    (Regs.back regs siteV (by simp [saved])) (by rw [← obj]; exact init)
    ((Changes.argument (len := 32) keep clear).trans data) next

/-- The SHA-256 digest is written to its buffer. -/
private theorem digestFirst (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite E (evalEntry + 13016) u) (ctx : u.regs 8 = E.sp + 1352#64)
    {msg : List UInt8} (data : Core.Sha.Buffered u.mem (E.sp + 1352#64) msg)
    (next : Hashed p H lib post S base start E mine k n old room last out cap rows b
      (Hash160.hash160 msg)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses
  have end_ := h.2.1.last
  rw [h.2.2, BitVec.add_assoc] at end_
  obtain ⟨w, path, same, hold, regs, pc, link, obj, dst⟩ :=
    hashFinalize linked room' site.hold ctx h.2.1.first end_
  rw [← site.pc] at path
  rw [← same] at h data
  have top := hold.all.1
  refine .code path (h.1.sha (s := .finalize) sha fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩
    (by decide) ⟨shaReceiver top fixed obj, ?_, ?_, ?_⟩ fun v siteV keep effect => ?_)
  · rw [dst]
    exact room'.own _ _ (by decide)
  · rw [dst, obj]
    exact (SlotsApart.spots (r := (1352#64, 104)) (s := (1560#64, 32)) (by decide)).reads
  · rw [dst]
    exact belowSlot top (by decide)
  have hash := effect msg (obj.symm ▸ data)
  rw [dst] at hash
  have all : Changes (spots E.sp digestSlots) w.mem v.mem := by
    refine keep.parts ?_
    simp only [CoreSha.Service.writes, lowest top, obj, dst, List.forall_mem_cons]
    exact ⟨slotIn (by decide), slotIn (by decide), slotIn (by decide), nofun⟩
  exact digestSecond cover fixed (h.keep fixed all) ⟨siteV.pc, hold.back siteV⟩
    (Regs.back regs siteV (by simp [saved])) hash next

/-- The top element goes to the SHA-256 context. -/
private theorem digestInput (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b bytes)
    (site : EvalSite E (evalEntry + 13000) u)
    (regs : Regs [(8, E.sp + 1352#64), (20, nextPlace out rows)] u.regs)
    (data : Core.Sha.Buffered u.mem (E.sp + 1352#64) [])
    (next : Hashed p H lib post S base start E mine k n old room last out cap (rows ++ [row]) b
      (Hash160.hash160 row.bytes)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  obtain ⟨header, -, few, source, -, short⟩ := h.1.top fixed
  obtain ⟨w, path, same, hold, ctx, pc, link, obj, src, count⟩ := hashWrite linked site.hold r8 r20
    source (place_even h.1.even rows) header.first header.last
  rw [← site.pc] at path
  rw [← same] at h data
  have top := hold.all.1
  have size : (word row.bytes.length).toNat = row.bytes.length := X86.Counts.value (by omega)
  have access := h.1.topSpan fixed
  refine .code path (h.1.sha (s := .write) sha fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩
    (by decide) ⟨shaReceiver top fixed obj, ?_, ?_, ?_⟩ fun v siteV keep effect => ?_)
  · rw [src, count, size]
    exact access.1
  · rw [src, count, size, obj]
    exact (access.2.mono (fixed.frame.slot 1352#64 104 (by decide))).reads
  · rw [src, count, size]
    exact belowBlock top fixed access.2
  obtain ⟨full, -⟩ := effect
  rw [obj, src, count, (h.1.top fixed).1.data] at full
  have msg := full [] data (by simp; omega)
  rw [List.nil_append] at msg
  simp only [CoreSha.Service.writes, obj] at keep
  exact digestFirst sha cover fixed (h.keep fixed (serviceKeep top (by decide) keep))
    ⟨siteV.pc, hold.back siteV⟩ ((siteV.kept 8 (by simp [saved])).trans ctx) msg next

/-- The digests of the top element, from the call of the first constructor to
the release of the element. -/
theorem hashDigest (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start cell E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b bytes)
    (hold : EvalHold E u.regs)
    (regs : Regs [(8, E.sp + 1352#64), (20, nextPlace out rows)] u.regs)
    (pc : u.pc = coreRV64Sha256CtorBase) (link : u.regs 1 = evalEntry + 13000)
    (obj : u.regs 10 = E.sp + 1352#64)
    (next : ∀ v, EvalSite E (evalEntry + 1812) v →
      Digesting p H S base start E mine k v.mem n old room last out cap (rows ++ [row]) b
        (Hash160.hash160 row.bytes) → Served p lib post v) : Served p lib post u := by
  have top := hold.all.1
  refine h.1.sha (s := .construct) sha fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩
    (by decide) (shaReceiver top fixed obj) fun v siteV keep init => ?_
  simp only [CoreSha.Service.writes, obj] at keep
  exact digestInput sha cover fixed (h.keep fixed (serviceKeep top (by decide) keep))
    ⟨siteV.pc, hold.back siteV⟩ (Regs.back regs siteV (by simp [saved])) (obj ▸ init) next

end BtcLean.Impl.ISA.RV64.CoreEval
