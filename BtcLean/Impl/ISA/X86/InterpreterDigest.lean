import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.X86.InterpreterDigestCode
import BtcLean.Impl.ISA.X86.InterpreterHashCall
import BtcLean.Impl.ISA.X86.InterpreterTemp

/-!
  # The digests of HASH160 on x86-64

  Both contexts and the inner digest are slots of the frame. The result
  goes to the block of a temporary vector.

  Checked claims:
  * `hashDigest`: the temporary vector ends up with the HASH160 of the top
    element.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out b pc back : Word} {E : EvalCall}
  {mine os : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {row : StackRow} {g : Nat → Word} {u : State} {post : State → Prop}

/-- The slots that the digests use. -/
def digestSlots : List (Word × Nat) :=
  [(18446744073709547512#64, 4096), (18446744073709551608#64, 8), (1280#64, 96), (1488#64, 104),
    (1712#64, 32)]

/-- The storage while the digests run: the state and the result vector. -/
def Digesting (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base start : Memory)
    (E : EvalCall) (mine : List (Word × Nat)) (k : Nat) (m : Memory) (n : Nat) (old : Word)
    (room : Nat) (last : List UInt8) (out : Word) (cap : Nat) (rows : List StackRow) (b : Word)
    (bytes : List UInt8) : Prop :=
  Stage H S base start E mine k m n old room last out cap rows [(b, 20)] ∧
    ByteVector m (E.sp + 960#64) b 20 bytes ∧ bytes.length = 20

/-- Steps in the slots of the digests keep both. -/
private theorem Digesting.keep
    (h : Digesting p H S base start E mine k m n old room last out cap rows b bytes)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp digestSlots) m heap) :
    Digesting p H S base start E mine k heap n old room last out cap rows b bytes :=
  ⟨h.1.changes fixed keep (by decide) (by decide),
    h.1.vectorSlots fixed h.2.1 (by decide) (by simp [scriptBlocks])
      (.changes keep (fixed.frame.owned h.1.work (by decide))) (by decide) (by decide), h.2.2⟩

/-- One slot is in the list. -/
private theorem slotIn {o : Word} {j : Nat} (mem : (o, j) ∈ digestSlots) :
    ∃ q ∈ spots E.sp digestSlots, Part (E.sp + o, j) q :=
  ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, .refl⟩

/-- The return link is in the list. -/
private theorem linkKeep (call : Calling E.sp fs g m pc back u) :
    Changes (spots E.sp digestSlots) m u.mem :=
  (link_changes call).parts (List.forall_mem_singleton.mpr (slotIn (by decide)))

/-- The final hash is written. -/
private theorem hashLast (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite fs E (evalEntry + 9647) u) (dst : u.regs 13 = b)
    (ctx : u.regs 0 = E.sp + 1280#64) {msg : List UInt8}
    (data : Core.Ripemd.Buffered u.mem (E.sp + 1280#64) msg)
    (next : ∀ v, EvalSite fs E (evalEntry + 9658) v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b
        (Ripemd160.ripemd160 msg) → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, r7, r6⟩ := digestLast (r := r) (f := f) (fs := fsV) linked room' top
  have later := h.keep fixed (linkKeep call)
  have mem : (b, 20) ∈ [((b : Word), 20)] := List.mem_singleton_self _
  have obj : w.regs 7 = E.sp + 1280#64 := r7.trans ctx
  have dst' : w.regs 6 = b := r6.trans dst
  have write : UserSpan p.writable b 20 := fixed.ses.writable later.1.work (r := (b, 20))
    ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [stageBlocks])), .refl⟩
    (show 20 < 2 ^ 47 by decide)
  have away := later.1.tempAway (r := (b, 20)) mem
  have gap : DisjointRead (E.sp + 1280#64) 96 b 20 :=
    (away.symm.mono (fixed.frame.slot 1280#64 96 (by decide))).reads
  have data' : Core.Ripemd.Buffered w.mem (E.sp + 1280#64) msg := by
    rw [call.mem, linkSlot_eq]
    exact data.after (fun _ _ far => far.read_store _ _)
      (SlotsApart.spots (r := (18446744073709551608#64, 8)) (s := (1280#64, 96))
        (by decide)).reads
  refine .code path (later.1.ripemd cover fixed call (path.direction.trans df) (by decide) obj
    ⟨⟨dst' ▸ write, dst' ▸ Calling.belowBlock call fixed away.symm⟩, obj ▸ dst' ▸ gap⟩
    fun v site keep effect => ?_)
  have hash := effect msg (obj.symm ▸ data')
  rw [dst'] at hash
  have keep' : Changes ((b, 20) :: spots E.sp digestSlots) w.mem v.mem := by
    refine keep.parts ?_
    simp only [CoreRipemd.Service.writes, Calling.lowest call, obj, dst', List.forall_mem_cons]
    obtain ⟨q1, m1, p1⟩ := slotIn (E := E) (o := 18446744073709547512#64) (j := 4096) (by decide)
    obtain ⟨q2, m2, p2⟩ := slotIn (E := E) (o := 1280#64) (j := 96) (by decide)
    exact ⟨⟨q1, List.mem_cons_of_mem _ m1, p1⟩, ⟨q2, List.mem_cons_of_mem _ m2, p2⟩,
      ⟨_, List.mem_cons_self, .refl⟩, nofun⟩
  have clear : Clear ((b, 20) :: spots E.sp digestSlots) (E.sp + 960#64) 24 :=
    Clear.apart (r := (E.sp + 960#64, 24)) (List.forall_mem_cons.mpr
      ⟨away.mono_right (fixed.frame.slot 960#64 24 (by decide)),
        fun q mem => spots_apart (os := digestSlots) (zs := [(960#64, 24)]) (by decide) q mem _
          (List.mem_singleton_self _)⟩)
  have clear0 := clear.field 0 8 (by decide)
  rw [show E.sp + 960#64 + BitVec.ofNat 64 0 = E.sp + 960#64 by simp] at clear0
  have size := Ripemd160.ripemd160_length msg
  obtain ⟨stage, vector, len⟩ := later
  have end_ := (keep'.read (clear.field 8 8 (by decide))).trans vector.last
  rw [len, ← size] at end_
  exact next v (.back site frame script)
    ⟨stage.fill fixed keep' (by decide) (by decide), ⟨(keep'.read clear0).trans vector.first, end_,
      (keep'.read (clear.field 16 8 (by decide))).trans vector.stop, size.le, by decide,
      vector.null, by rw [size]; exact hash⟩, size⟩

/-- The slots that a hash function may change are in the list. -/
private theorem serviceKeep (call : Calling E.sp fs g m pc back u) {j : Nat} {o : Word}
    (mem : (o, j) ∈ digestSlots)
    (keep : Changes [(u.regs 4 - 4096, 4096), (E.sp + o, j)] u.mem heap) :
    Changes (spots E.sp digestSlots) u.mem heap := by
  refine keep.parts ?_
  rw [Calling.lowest call]
  exact List.forall_mem_cons.mpr ⟨slotIn (by decide), List.forall_mem_singleton.mpr (slotIn mem)⟩

/-- The digest goes to the RIPEMD-160 context. -/
private theorem hashFeed (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite fs E (evalEntry + 9631) u) (dst : u.regs 13 = b)
    (ctx : u.regs 3 = E.sp + 1280#64) (src : u.regs 14 = E.sp + 1712#64) {msg : List UInt8}
    (init : Core.Ripemd.Initial u.mem (E.sp + 1280#64))
    (data : ShaReply.argument u.mem (E.sp + 1712#64) 32 = msg)
    (next : ∀ v, EvalSite fs E (evalEntry + 9658) v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b
        (Ripemd160.ripemd160 msg) → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, r7, r6, r2⟩ := digestFeed (r := r) (f := f) (fs := fsV) linked room'
    top
  have later := h.keep fixed (linkKeep call)
  have obj : w.regs 7 = E.sp + 1280#64 := r7.trans ctx
  have src' : w.regs 6 = E.sp + 1712#64 := r6.trans src
  have init' : Core.Ripemd.Initial w.mem (E.sp + 1280#64) := by
    rw [call.mem, linkSlot_eq]
    exact init.after (fun _ _ far => far.read_store _ _)
      (SlotsApart.spots (r := (18446744073709551608#64, 8)) (s := (1280#64, 96))
        (by decide)).reads
  have data' : ShaReply.argument w.mem (E.sp + 1712#64) 32 = msg := by
    have clear : Clear (spots E.sp [(18446744073709551608#64, 8)]) (E.sp + 1712#64) 32 :=
      Clear.apart (r := (E.sp + 1712#64, 32)) fun q mem =>
        spots_apart (zs := [(1712#64, 32)]) (by decide) q mem _ (List.mem_singleton_self _)
    exact ((link_changes call).argument clear).trans data
  refine .code path (later.1.ripemd (s := .write) cover fixed call (path.direction.trans df)
    (by decide) obj ⟨obj.symm ▸ init', r2, ⟨?_, ?_⟩, ?_⟩ fun v site keep effect => ?_)
  · rw [src']
    exact room'.load _ _ (by decide)
  · rw [src']
    exact Calling.belowSlot call (by decide)
  · rw [src', obj]
    exact (SlotsApart.spots (r := (1280#64, 96)) (s := (1712#64, 32)) (by decide)).reads
  obtain ⟨full, r0⟩ := effect
  rw [obj, src', data'] at full
  simp only [CoreRipemd.Service.writes, obj] at keep
  exact hashLast cover fixed (later.keep fixed (serviceKeep call (by decide) keep))
    (.back site frame script) ((site.kept 13 (by simp [calleeSaved])).trans dst)
    (r0.trans obj) full next

/-- The RIPEMD-160 context is constructed. -/
private theorem hashSecond (cover : lib.Covers (CoreRipemd.library p))
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite fs E (evalEntry + 9616) u) (dst : u.regs 13 = b)
    (src : u.regs 14 = E.sp + 1712#64) {msg : List UInt8}
    (data : ShaReply.argument u.mem (E.sp + 1712#64) 32 = msg)
    (next : ∀ v, EvalSite fs E (evalEntry + 9658) v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b
        (Ripemd160.ripemd160 msg) → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, obj⟩ := digestRipemd (r := r) (f := f) (fs := fsV) linked room'
    top frame
  have later := h.keep fixed (linkKeep call)
  refine .code path (later.1.ripemd (s := .construct) cover fixed call (path.direction.trans df)
    (by decide) obj trivial fun v site keep init => ?_)
  have kept := site.kept
  rw [calleeSaved_all] at kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  simp only [CoreRipemd.Service.writes, obj, Calling.lowest call] at keep
  have clear : Clear (spots E.sp [(18446744073709551608#64, 8), (18446744073709547512#64, 4096),
      (1280#64, 96)]) (E.sp + 1712#64) 32 :=
    Clear.apart (r := (E.sp + 1712#64, 32)) fun q mem =>
      spots_apart (zs := [(1712#64, 32)]) (by decide) q mem _ (List.mem_singleton_self _)
  have all : Changes (spots E.sp [(18446744073709551608#64, 8), (18446744073709547512#64, 4096),
      (1280#64, 96)]) m v.mem :=
    ((link_changes call).mono fun q mem => by
      rw [List.mem_singleton.mp mem]; exact List.mem_cons_self).trans
      (keep.mono fun q mem => List.mem_cons_of_mem _ mem)
  refine hashFeed cover fixed (later.keep fixed (serviceKeep call (o := 1280#64) (j := 96)
    (by decide) (by rw [Calling.lowest call]; exact keep))) ⟨site.pc, site.top,
      kept.2.1.trans frame, kept.2.2.1.trans script, site.tls, site.direction⟩
    (kept.2.2.2.1.trans dst) kept.1 (kept.2.2.2.2.1.trans src)
    (by rw [← obj]; exact init) ((all.argument clear).trans data) next

/-- The SHA-256 digest is written to its buffer. -/
private theorem hashFirst (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap rows b bytes)
    (site : EvalSite fs E (evalEntry + 9574) u) (ctx : u.regs 3 = E.sp + 1488#64)
    {msg : List UInt8} (data : Core.Sha.Buffered u.mem (E.sp + 1488#64) msg)
    (next : ∀ v, EvalSite fs E (evalEntry + 9658) v →
      Digesting p H S base start E mine k v.mem n old room last out cap rows b
        (Hash160.hash160 msg) → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have end_ := h.2.1.last
  rw [h.2.2, BitVec.add_assoc] at end_
  have first := h.2.1.first
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, r7, dst⟩ := digestFinalize (r := r) (f := f) (fs := fsV) linked room'
    top frame first end_
  have later := h.keep fixed (linkKeep call)
  have obj : w.regs 7 = E.sp + 1488#64 := r7.trans ctx
  have clear : Clear (spots E.sp [(18446744073709551608#64, 8)]) (E.sp + 1488#64) 104 :=
    Clear.apart (r := (E.sp + 1488#64, 104)) fun q mem =>
      spots_apart (zs := [(1488#64, 104)]) (by decide) q mem _ (List.mem_singleton_self _)
  have data' := data.changes (link_changes call) clear
  refine .code path (later.1.sha (s := .finalize) sha fixed call (path.direction.trans df)
    (by decide) obj ⟨?_, ?_, ?_⟩ fun v site keep effect => ?_)
  · rw [dst]
    exact room'.store _ _ (by decide)
  · rw [dst, obj]
    exact (SlotsApart.spots (r := (1488#64, 104)) (s := (1712#64, 32)) (by decide)).reads
  · rw [dst]
    exact Calling.belowSlot call (by decide)
  have hash := effect msg (obj.symm ▸ data')
  rw [dst] at hash
  have kept := site.kept
  rw [calleeSaved_all] at kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  have all : Changes (spots E.sp digestSlots) w.mem v.mem := by
    refine keep.parts ?_
    simp only [CoreSha.Service.writes, Calling.lowest call, obj, dst, List.forall_mem_cons]
    exact ⟨slotIn (by decide), slotIn (by decide), slotIn (by decide), nofun⟩
  exact hashSecond cover fixed (later.keep fixed all) ⟨site.pc, site.top, kept.2.1.trans frame,
    kept.2.2.1.trans script, site.tls, site.direction⟩ kept.2.2.2.1 kept.2.2.2.2.1 hash next

/-- The top element goes to the SHA-256 context. -/
private theorem hashInput (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b bytes)
    (site : EvalSite fs E (evalEntry + 9555) u) (ctx : u.regs 3 = E.sp + 1488#64)
    (at_ : u.regs 13 = nextPlace out rows)
    (data : Core.Sha.Buffered u.mem (E.sp + 1488#64) [])
    (next : ∀ v, EvalSite fs E (evalEntry + 9658) v →
      Digesting p H S base start E mine k v.mem n old room last out cap (rows ++ [row]) b
        (Hash160.hash160 row.bytes) → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨header, -, few, source, -, short⟩ := h.1.top fixed
  have begin_ := header.first
  have end_ := header.last
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, call, r7, src, count⟩ := digestWrite (r := r) (f := f) (fs := fsV) linked
    room' top at_ source begin_ end_
  have later := h.keep fixed (linkKeep call)
  have obj : w.regs 7 = E.sp + 1488#64 := r7.trans ctx
  have clear : Clear (spots E.sp [(18446744073709551608#64, 8)]) (E.sp + 1488#64) 104 :=
    Clear.apart (r := (E.sp + 1488#64, 104)) fun q mem =>
      spots_apart (zs := [(1488#64, 104)]) (by decide) q mem _ (List.mem_singleton_self _)
  have data' := data.changes (link_changes call) clear
  have size : (word row.bytes.length).toNat = row.bytes.length := Counts.value (by omega)
  have access := later.1.topSpan fixed
  refine .code path (later.1.sha (s := .write) sha fixed call (path.direction.trans df)
    (by decide) obj ⟨?_, ?_, ?_⟩ fun v site keep effect => ?_)
  · rw [src, count, size]
    exact access.1
  · rw [src, count, size, obj]
    exact (access.2.mono (fixed.frame.slot 1488#64 104 (by decide))).reads
  · rw [src, count, size]
    exact Calling.belowBlock call fixed access.2
  obtain ⟨full, -⟩ := effect
  rw [obj, src, count, (later.1.top fixed).1.data] at full
  have msg := full [] data' (by simp; omega)
  rw [List.nil_append] at msg
  simp only [CoreSha.Service.writes, obj] at keep
  exact hashFirst sha cover fixed (later.keep fixed (serviceKeep call (by decide) keep))
    (.back site frame script) ((site.kept 3 (by simp [calleeSaved])).trans ctx) msg next

/-- The digests of the top element, up to the release of its block. -/
theorem hashDigest (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start fs E)
    (h : Digesting p H S base start E mine k u.mem n old room last out cap (rows ++ [row]) b bytes)
    (site : EvalSite fs E (evalEntry + 9523) u) (at_ : u.regs 13 = nextPlace out rows)
    (next : ∀ v, EvalSite fs E (evalEntry + 9658) v →
      Digesting p H S base start E mine k v.mem n old room last out cap (rows ++ [row]) b
        (Hash160.hash160 row.bytes) → Served p lib post v) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.1.work
  have room' := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, clear, call, obj⟩ := digestStart (r := r) (f := f) (fs := fsV) linked
    room' top frame df
  have later := (h.keep fixed (clear.parts (List.forall_mem_singleton.mpr
    (slotIn (by decide))))).keep fixed (linkKeep call)
  refine .code path (later.1.sha (s := .construct) sha fixed call (path.direction.trans df)
    (by decide) obj trivial fun v site keep init => ?_)
  have kept := site.kept
  rw [calleeSaved_all] at kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  simp only [CoreSha.Service.writes, obj] at keep
  exact hashInput sha cover fixed (later.keep fixed (serviceKeep call (by decide) keep))
    ⟨site.pc, site.top, kept.2.1.trans frame, kept.2.2.1.trans script, site.tls, site.direction⟩
    kept.1 (kept.2.2.2.1.trans at_) (obj ▸ init) next

end BtcLean.Impl.ISA.X86.Interpreter
