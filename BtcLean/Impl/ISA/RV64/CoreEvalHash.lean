import BtcLean.Impl.ISA.RV64.CoreEvalDigest
import BtcLean.Impl.ISA.RV64.CoreEvalDup
import BtcLean.Impl.ISA.RV64.CoreEvalHashPushCode
import BtcLean.Impl.ISA.RV64.CoreEvalRelease
import BtcLean.Impl.ISA.RV64.CoreEvalShort
import BtcLean.Impl.ISA.RV64.CoreEvalStackOpcode

/-!
  # HASH160 on RV64

  Checked claims:
  * `hashRuns`: the opcode has the result of the reference on every stack
    that passed the size check. It uses at most three requests.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out b t o : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n c room cap : Nat} {last bytes : List UInt8}
  {rows : List StackRow} {row : StackRow} {u : State} {post : State → Prop}

/-- A temporary vector is the same after the top element is removed. -/
theorem Untouched.vector (h : Untouched E os temp m heap) (v : ByteVector m (E.sp + o) t c bytes)
    (mem : (t, c) ∈ temp) (full : bytes.length = c) (quiet : Quiet os o 8)
    (quiet8 : Quiet os (o + 8#64) 8) (quiet16 : Quiet os (o + 16#64) 8) :
    ByteVector heap (E.sp + o) t c bytes := by
  have two := h.1 _ _ quiet8
  have three := h.1 _ _ quiet16
  have data := h.2 _ mem
  rw [← BitVec.add_assoc] at two three
  exact ⟨(h.1 _ _ quiet).trans v.first, two.trans v.last, three.trans v.stop, v.fits, v.small,
    v.null, by rw [full]; exact data.trans (full ▸ v.data)⟩

/-- The copy of the digest is pushed, and the vector is released. -/
private theorem hashPlace (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap rows [(b, 20)])
    (vector : ByteVector u.mem (E.sp + 816#64) b 20 bytes) (len : bytes.length = 20)
    (few : rows.length ≤ 1000)
    (site : EvalSite E (evalEntry + 1852) u) (at_ : u.regs 8 = nextPlace out rows)
    (next : Going p H lib post S base start E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have some : b ≠ 0 := fun eq => absurd (vector.null.mpr eq) (by decide)
  have blocks : [(b, 20)] = scriptBlocks b 20 := (blocks_some (by decide)).symm
  have source := h.slotItem fixed vector (by decide) (by decide) (by decide)
    fun q mem => List.mem_append_right _ (blocks ▸ mem)
  refine h.append (os := []) (spill := []) fixed source (by omega)
    (few.trans (by decide)) ⟨by simp, by simp⟩
    (len.symm ▸ hashAppend some site.hold site.pc at_ (fixed.frame.room fixed.ses) readVec
      fixed.vecEven) fun w array more a done keep stageW => ?_
  exact Stage.release (free := evalEntry + 1974) (slot := 816) (back := evalEntry + 1992) fixed
    (by simp [releasePlaces])
    (blocks ▸ stageW) (by decide) (source.stop keep) (len ▸ done) stackItems_snoc next

/-- The top element is removed. -/
private theorem hashRemove (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap (rows ++ [row])
      [(b, 20)])
    (vector : ByteVector u.mem (E.sp + 816#64) b 20 bytes) (len : bytes.length = 20)
    (few : rows.length ≤ 1000) (site : EvalSite E (evalEntry + 1812) u)
    (next : Going p H lib post S base start E mine k n (bytes :: stackItems rows)) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  have writeVec : Span p.writable E.vec 24 :=
    span_part fixed.ses.write fixed.inside fixed.ses.gap
  obtain ⟨header, end_, small, source, -, -⟩ := h.top fixed
  have moved {heap : Memory} (same : Untouched E [] [(b, 20)] u.mem heap) :
      ByteVector heap (E.sp + 816#64) b 20 bytes :=
    same.vector vector (List.mem_singleton_self _) len (by decide) (by decide) (by decide)
  refine h.popped (os := []) (vals := []) (back := evalEntry + 1850)
    (Q := fun t => t.pc = evalEntry + 1852 ∧ t.regs 8 = nextPlace out rows) fixed (by decide)
    (by simp) (by simp) (by simp) (by simp) ?_ ?_ ?_
  · refine runThen (site.pc ▸ hashPop linked site.hold (end_differs rfl small).1 h.stack.first end_
      readVec writeVec fixed.vecEven source (place_even h.even _) (h.topVec fixed) header.first
      header.stop) ?_
    rintro t ⟨same, holdT, rest⟩
    refine ⟨t, .refl, ?_, ?_, holdT, by simp [Regs], rest⟩
    · rw [same]
      exact .store (off := 0) List.mem_cons_self (by decide) (BitVec.add_zero _).symm _ _
    · rw [same]
      exact X86.StackReads.eight _ _ _
  · exact fun t done holdT _ same stageT =>
      hashPlace fixed stageT (moved same) len few ⟨done.1, holdT⟩ done.2 next
  · intro z pcZ holdZ _ same stageZ
    obtain ⟨t, path, pcT, memT, holdT, r8⟩ := hashPopped (r := z.regs)
      (fixed.linked.work fixed.ses stageZ.work) holdZ readVec fixed.vecEven
    rw [← pcZ] at path
    exact .code path (hashPlace fixed (memT.symm ▸ stageZ) (memT.symm ▸ moved same) len few
      ⟨pcT, holdT⟩ (r8.trans stageZ.stack.last) next)

/-- The block for the digest is cleared. -/
private theorem hashReady (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 2) u.mem n old room last out cap (rows ++ [row])
      [(b, 20)]) (nonnull : b ≠ 0) (few : rows.length ≤ 1000)
    (site : EvalSite E (evalEntry + 1746) u)
    (regs : Regs [(8, b + 20#64), (20, nextPlace out rows)] u.regs)
    (first : readLE u.mem (E.sp + 816#64) 8 = b)
    (stop : readLE u.mem (E.sp + 832#64) 8 = b + 20#64)
    (opcode : readLE u.mem (E.sp + 204#64) 4 = word 0xa9)
    (next : Going p H lib post S base start E mine k n
      (Hash160.hash160 row.bytes :: stackItems rows)) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  obtain ⟨w, path, keep, hold, regs, pc, link, obj, end_⟩ :=
    hashStart linked (fixed.frame.room fixed.ses) site.hold r8 r20 opcode
  rw [← site.pc] at path
  have stage := h.changes fixed keep (by decide) (by decide)
  have other (o : Word) (gap : ∀ z ∈ [((824#64 : Word), 8), (1352#64, 104)],
      SlotsApart z (o, 8)) : readLE w.mem (E.sp + o) 8 = readLE u.mem (E.sp + o) 8 :=
    keep.read (Clear.apart (r := (E.sp + o, 8)) (List.forall_mem_map.mpr
      fun z mem => (gap z mem).spots))
  have len : (ShaReply.argument w.mem b (word 20)).length = 20 := by
    simp [ShaReply.argument, word]
  refine .code path (hashDigest sha cover fixed (b := b)
    (bytes := ShaReply.argument w.mem b (word 20))
    ⟨stage, ⟨(other _ (by decide)).trans first, ?_, ?_, len.le, by decide,
      ⟨fun eq => absurd eq (by decide), fun eq => absurd eq nonnull⟩, by rw [len]⟩, len⟩
    hold regs pc link obj fun x siteX done => hashRemove fixed done.1 done.2.1 done.2.2 few siteX
      next)
  · rw [len, BitVec.add_assoc]
    exact end_
  · rw [BitVec.add_assoc]
    exact (other _ (by decide)).trans stop

/-- The HASH160 handler from its first instruction to the end of the opcode. -/
theorem hashOpcode (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (CoreRipemd.library p)) (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 3) u.mem n old room last out cap (rows ++ [row]) [])
    (few : rows.length ≤ 1000)
    (site : EvalSite E (evalEntry + 1630) u) (code : u.regs 11 = word 0xa9)
    (opcode : readLE u.mem (E.sp + 204#64) 4 = word 0xa9)
    (next : Going p H lib post S base start E mine k n
      (Hash160.hash160 row.bytes :: stackItems rows)) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  have linked := fixed.linked.work fixed.ses h.work
  have readVec : Span p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨-, end_, small, -, -, -⟩ := h.top fixed
  obtain ⟨w, path, keep, hold, regs, pc, link, count⟩ := hashEnter linked room' site.hold code
    readVec fixed.vecEven h.stack.first end_ rfl small
  rw [← site.pc] at path
  have stage := h.changes fixed keep (by decide) (by decide)
  refine .code path (stage.create fixed ⟨pc, rfl, link, hold.all.1, fun _ _ => rfl⟩ (by decide)
    count (by decide) (by decide) fun v siteV nonnull keepV stageV => ?_)
  have slotKept {o : Word} {j : Nat} (sep : SlotsApart (o, j) (204#64, 4)) :
      ∀ q ∈ spots E.sp [(o, j)], Apart q (E.sp + 204#64, 4) :=
    List.forall_mem_singleton.mpr sep.spots
  have part : Part (E.sp + 204#64, 4) S := fixed.frame.slot 204#64 4 (by decide)
  have opcodeV : readLE v.mem (E.sp + 204#64) 4 = word 0xa9 := by
    refine (keepV.read (stage.work.owned (r := (E.sp + 204#64, 4)) ⟨S, List.mem_cons_self, part⟩)
      (Clear.apart (r := (E.sp + 204#64, 4))
        (slotKept (o := 18446744073709547520#64) (j := 4096) (by decide)))).trans ?_
    exact (keep.read (Clear.apart (r := (E.sp + 204#64, 4)) (slotKept (by decide)))).trans opcode
  have write : Span p.writable (v.regs 10) 20 := fixed.ses.writable stageV.work
    (r := (v.regs 10, 20)) ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
      (by simp [stageBlocks])), .refl⟩
  have holdV := hold.back siteV
  have regsV := Regs.back regs siteV (by simp [saved])
  simp only [Regs, List.forall_mem_cons] at regsV
  obtain ⟨r8, r20, r25, -⟩ := regsV
  obtain ⟨z, path, keepZ, holdZ, regsZ, pcZ, linkZ, x10, x11, x12, first, stop⟩ :=
    hashClear (r := v.regs) (fixed.linked.work fixed.ses stageV.work) room' holdV r8 r20 r25 rfl
      write
  rw [← siteV.pc] at path
  have stageZ := stageV.fill fixed keepZ (by decide) (by decide)
  have away : Apart (v.regs 10, 20) S := stageZ.tempAway (r := (v.regs 10, 20)) (by simp)
  have opcodeZ : readLE z.mem (E.sp + 204#64) 4 = word 0xa9 :=
    (keepZ.read (Clear.apart (r := (E.sp + 204#64, 4)) (List.forall_mem_cons.mpr
      ⟨away.mono_right part, slotKept (by decide)⟩))).trans opcodeV
  have tailPart : Part (v.regs 10 + 1#64, 19) (v.regs 10, 20) :=
    Part.at_ (s := (v.regs 10, 20)) 1#64 19 (by dsimp only; decide)
  have top := holdZ.all.1
  refine .code path (stageZ.sha (s := .fill) sha fixed ⟨pcZ, rfl, linkZ, top, fun _ _ => rfl⟩
    (by decide) ?_ fun x siteX keepX _ => ?_)
  · refine ⟨?_, ?_⟩ <;> rw [x10, x12]
    · exact write.field 1 19 (by decide)
    · exact belowBlock top fixed (away.mono tailPart).symm
  have all : Changes ((v.regs 10, 20) :: spots E.sp [(18446744073709547520#64, 4096)]) z.mem
      x.mem := by
    refine keepX.parts ?_
    simp only [CoreSha.Service.writes, lowest top, x10, x12, List.forall_mem_cons]
    exact ⟨⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .refl⟩,
      ⟨_, List.mem_cons_self, tailPart⟩, nofun⟩
  have kept (o : Word) (j : Nat) (fit : (o + 65776#64).toNat + j ≤ 67520)
      (gap : SlotsApart (18446744073709547520#64, 4096) (o, j)) :
      readLE x.mem (E.sp + o) j = readLE z.mem (E.sp + o) j :=
    all.read (Clear.apart (r := (E.sp + o, j)) (List.forall_mem_cons.mpr
      ⟨away.mono_right (fixed.frame.slot o j fit), List.forall_mem_singleton.mpr gap.spots⟩))
  exact hashReady sha cover fixed (stageZ.fill fixed all (by decide) (by decide)) nonnull few
    ⟨siteX.pc, holdZ.back siteX⟩ (Regs.back regsZ siteX (by simp [saved]))
    ((kept _ _ (by decide) (by decide)).trans first)
    ((kept _ _ (by decide) (by decide)).trans stop)
    ((kept _ _ (by decide) (by decide)).trans opcodeZ) next

/-- OP_HASH160. -/
theorem hashRuns : StackRuns 3 0xa9 := by
  intro p H lib S base start cell E table tx cache ctx c encode pair mine k old room data out cap
    rows next s u post around at_ _ done
  have h := at_.stage
  have site : EvalSite E (evalEntry + 1630) u := at_.site
  have few := at_.few
  change StackHandled p H lib post S base start E mine k
    (Script.Interpreter.hashTop Hash160.hash160 s) at done
  unfold Script.Interpreter.hashTop at done
  rw [← at_.items] at done
  rcases List.eq_nil_or_concat' rows with rfl | ⟨front, row, rfl⟩
  · exact missingOne (o := 1630) around.fixed h (by decide) site done
  · rw [stackItems_snoc] at done
    simp only [List.length_append, List.length_singleton] at few
    exact hashOpcode around.services.sha around.services.ripemd around.fixed h (by omega) site
      at_.code at_.opcode (Checking.going around.fixed done)

end BtcLean.Impl.ISA.RV64.CoreEval
