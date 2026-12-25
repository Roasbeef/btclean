import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.CoreTapCheckReply
import BtcLean.Impl.ISA.X86.CoreTapTweakMain
import BtcLean.Script.Taproot.Tweak

/-!
  # x86-64 XOnlyPubKey::CheckTapTweak

  Checked claims:
  * From its entry to its return the function decides whether the output key
    and its parity are those of BIP341 for the internal key and the root.
  * It changes only its stack block.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Taproot (tweakPubKey tapTweak)
open BtcLean.Secp256k1 (Point parseXOnly)
open Core.SecpParse
open Hasher (Texts user)
open ShaReply (argument)
open StackBlock (Away Foreign Nested Within spots spots_cover spots_mono clearSpot)
open XOnly (low low_eq Globals)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp out key root a : Word} {s t : State} {odd : Bool}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {m heap : Memory}
  {n : Nat} {pc back : Word} {g : Nat → Word}

/-- The ranges of the stack block that change. -/
abbrev work : List (Word × Nat) := [low, (0#64, 168)]

private theorem outside (h : Away block sp a n) :
    DisjointRead (sp - BitVec.ofNat 64 49160) 49328 a n := by
  rw [show sp - BitVec.ofNat 64 49160 = sp + low.1 from low_eq sp]
  exact h

/-- What the function needs until its return. -/
private theorem Request.later (r : Request p sp s out key root odd)
    (keep : Changes (spots sp work) s.mem m) :
    Texts codes p m ∧ Globals p block sp s.fsBase m ∧
      readLE m (s.fsBase + 40#64) 8 = readLE s.mem (s.fsBase + 40#64) 8 ∧
      Core.Sha.Buffered m CoreTapTweak.tagged (Core.Bip341.tagPrefix "TapTweak") ∧
      (∀ a, Foreign (user p) block sp a 32 → argument m a 32#64 = argument s.mem a 32#64) ∧
      Changes [(sp + block.1, block.2)] s.mem m := by
  have fit : Within block work := by decide
  have own := r.room.spots (os := work) (by decide)
  obtain ⟨globals, same⟩ := r.globals.after keep own fit
  exact ⟨r.texts.after keep own, globals, same, r.tag.changes keep (r.tagArea.2.clear fit),
    fun a area => keep.argument (area.2.clear fit),
    StackBlock.spots_block (rs := []) (z := block) (by simpa using keep) fit⟩

/-- The function itself is mapped. -/
private theorem text (h : Texts codes p heap) : Text p heap := h.routines _ List.mem_cons_self

/-- The call instruction stores only the return link. -/
private theorem linked (call : Calling sp s.fsBase g m pc back t) :
    Changes (spots sp [low]) m t.mem := by
  rw [call.mem, linkSlot_eq]
  exact StackBlock.spotStore (r := low) (by simp) (by decide) _ _

/-- The parity is passed on as an int. Only its low byte counts. -/
private theorem widened (x : Word) (h : x.truncate 8 = if odd then (1 : BitVec 8) else 0) :
    ((((x.truncate 32).zeroExtend 64).truncate 8).zeroExtend 64).truncate 32 =
      if odd then (1 : BitVec 32) else 0 := by
  cases odd
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    bv_decide
  · simp only [↓reduceIte] at h ⊢
    bv_decide

/-- The verdict is in place, and the saved values are intact. -/
private theorem close (r : Request p sp s out key root odd) {ok : Bool} {site : Word}
    (call : CallSite sp s.fsBase g site t)
    (path : site = here + 118 ∧
        (t.regs 0).truncate 32 = (if ok then (1 : BitVec 32) else 0) ∨
      site = here + 68 ∧ (t.regs 0).truncate 32 = 0 ∧ ok = false)
    (keep : Changes (spots sp work) s.mem t.mem)
    (held : Slots t.mem sp (saved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 168#64) 8))) : Served p lib (Reply sp s ok) t := by
  obtain ⟨texts, -, same, -, -, whole⟩ := r.later keep
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨pc, top, -, tls, df⟩ := call
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path1, pc1, tls1, mem1, top1, -, bit⟩ :=
    bit (p := p) (f := f0) (fs := s.fsBase) (text texts) path
  obtain ⟨pc1', r1, f1, m1, fs1⟩ := u
  dsimp only at *
  subst pc1 tls1 mem1
  obtain ⟨-, v, path2, pc2, top2, kept2, tls2, mem2, val⟩ := leave (f := f1) (text texts) r.room
    (top1.trans top) r.globals.guard.1 same held r.link
  refine .code (path1.trans path2) (.done ⟨⟨?_, ?_, kept2, tls2,
    path2.direction.trans (path1.direction.trans df)⟩, by rw [val]; exact bit, mem2 ▸ whole⟩)
  · rw [pc2, r.top]
  · rw [top2, r.top, BitVec.add_assoc]
    rfl

/-- From its entry to its return, x86-64 CheckTapTweak decides whether the
output key commits to the internal key and the root. -/
theorem checkTapTweak (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp s out key root odd) :
    Served p lib (Reply sp s (decide (tweakPubKey (argument s.mem key 32#64)
      (argument s.mem root 32#64) = some (odd, argument s.mem out 32#64)))) s := by
  have start : s = ⟨here, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  obtain ⟨-, u, path, m1, call, a7, a6, a2, first, held⟩ := parseSite (f := s.flags)
    (text r.texts) r.room r.top r.globals.guard.1 (outside r.globals.guard.2) rfl rfl
    r.globals.linked.slotRead (outside r.globals.slot) r.globals.linked.slot
  rw [← start] at path
  have dir := path.direction.trans r.direction
  have one : Changes (spots sp work) s.mem u.mem :=
    (spots_cover first (by decide)).trans (spots_mono (linked call) (by simp))
  obtain ⟨-, globals1, -, -, args1, -⟩ := r.later one
  have clear {a : Word} {n : Nat} (h : Foreign (user p) block sp a n) :
      DisjointRead (sp + low.1) low.2 a n ∧ DisjointRead (sp + 32#64) 64 a n :=
    ⟨h.2.clear (os := [low]) (by decide) (sp + low.1, low.2) (by simp [spots]),
      h.2.clear (os := [(32#64, 64)]) (by decide) (sp + 32#64, 64) (by simp [spots])⟩
  have object : DisjointRead (sp + low.1) low.2 (sp + 32#64) 64 :=
    DisjointRead.atOffsets sp (by decide)
  refine .code path (XOnly.serve cover (XOnly.entry call r.room dir (by decide)) globals1.linked
    (k := .parse) call.pc ?_ ?_)
  · refine ⟨a7, ?_, ?_, ?_, ?_⟩
    · rw [a6]; exact r.room.store _ _ (by decide)
    · rw [a6]; exact XOnly.below call object
    · rw [a2, r.keyArg]; exact ⟨r.keyArea.1, XOnly.below call (clear r.keyArea).1⟩
    · rw [a6, a2, r.keyArg]; exact (clear r.keyArea).2
  intro v back delta effect
  obtain ⟨code, res, good⟩ := effect
  have delta1 : Changes (spots sp [low, (32#64, 64)]) u.mem v.mem := by
    have : Changes (spots sp [(low.1, 49152), (32#64, 64)]) u.mem v.mem := by
      simpa [XOnly.Service.writes, call.secpScratch, a6, spots] using delta
    exact spots_cover this (by decide)
  have held1 := held.changes (lo := 104) (n := 72)
    ((spots_mono (linked call) (by simp)).trans delta1) (clearSpot _ _ _ (by decide))
    (by simp [saved])
  have two : Changes (spots sp work) s.mem v.mem := one.trans (spots_cover delta1 (by decide))
  rw [a6, a2, r.keyArg, args1 key r.keyArea] at good
  have site := call.returned back
  cases lifted : parseXOnly (argument s.mem key 32#64) with
  | none =>
    obtain rfl := good.zero_iff.mpr lifted
    have bad : tweakPubKey (argument s.mem key 32#64) (argument s.mem root 32#64) = none := by
      simp [tweakPubKey, lifted]
    rw [bad]
    exact close r site (.inr ⟨rfl, res, rfl⟩) two held1
  | some point =>
    have ok : code = 1 := by rw [good.1, xonlyCode, lifted]; rfl
    subst ok
    have obj := good.represents lifted
    obtain ⟨texts2, -⟩ := r.later two
    obtain ⟨pcv, rv, fv, mv, fsv⟩ := v
    obtain ⟨vpc, vtop, vkept, vtls, vdf⟩ := site
    dsimp only at *
    subst vpc vtls
    obtain ⟨-, w, path, call2, b7, b6, b2⟩ := hashSite (f := fv) (fs := s.fsBase) (text texts2)
      r.room vtop res
    have linked2 := linked call2
    have three := two.trans (spots_mono linked2 (by simp))
    obtain ⟨texts3, -, -, tag3, args3, -⟩ := r.later three
    have fit : Nested block CoreTapTweak.routine.zone 18446744073709551360#64 := by decide
    have zero : sp + 0#64 = sp := BitVec.add_zero sp
    have mine {a : Word} {n : Nat} (h : Foreign (user p) block sp a n) :
        DisjointRead sp 32 a n := by
      have := h.2.clear (os := [(0#64, 32)]) (by decide) (sp + 0#64, 32) (by simp [spots])
      rwa [zero] at this
    have back2 : sp + 18446744073709551360#64 + 248#64 = sp - 8 := by
      rw [linkSlot_eq, BitVec.add_assoc]
      rfl
    have request : CoreTap.Request CoreTapTweak.routine "TapTweak" CoreTapTweak.tagged p
        (sp + 18446744073709551360#64) w sp := by
      refine {
        pc := call2.pc
        top := call2.top.trans back2.symm
        direction := path.direction.trans vdf
        texts := texts3.part (by simp)
        room := r.room.nested _ (by decide) (by decide) (by decide)
        link := ?_
        destArg := b7
        tagArea := r.tagArea.nested fit
        tag := tag3
        guard := call2.tls ▸ r.globals.guard.nested fit
        write := r.room.storeTop _ (by decide)
        dest := ⟨r.room.loadTop _ (by decide), ?_⟩
        apart := ⟨call2.tls ▸ mine r.globals.guard, ?_⟩ }
      · have := call2.link
        rw [call2.top, ← back2] at this
        rw [show readLE w.mem (sp + 18446744073709551360#64 +
          BitVec.ofNat 64 (CoreTap.frame CoreTapTweak.routine)) 8 = here + 93 from this]
        decide
      · unfold StackBlock.Away
        rw [BitVec.add_assoc]
        have := DisjointRead.atOffsets (count := 32) (width := CoreTapTweak.routine.zone.2)
          (dst := 18446744073709551360#64 + CoreTapTweak.routine.zone.1) (src := 0#64) sp
          (by decide)
        rwa [zero] at this
      · have := DisjointRead.atOffsets (count := 8) (width := 32) (dst := 0#64)
          (src := 18446744073709551608#64) sp (by decide)
        rw [zero, ← linkSlot_eq, ← back2] at this
        exact this
    have keyReg : w.regs 6 = key := b6.trans ((vkept 3 (by decide)).trans r.keyArg)
    have rootReg : w.regs 2 = root := b2.trans ((vkept 14 (by decide)).trans r.rootArg)
    refine .code path (((CoreTapTweak.computeTapTweakHash request keyReg rootReg r.some
      (r.keyArea.nested fit) (r.rootArea.nested fit) (mine r.keyArea)
      (mine r.rootArea)).widen sha).bind fun x reply => ?_)
    have delta2 : Changes (spots sp [low, (0#64, 32)]) w.mem x.mem := by
      refine spots_cover (os := [(0#64, 32), (18446744073709547256#64, 4352)]) ?_ (by decide)
      refine reply.mem.mono fun q mem => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact List.mem_map.mpr ⟨(0#64, 32), by simp, by rw [zero]⟩
      · exact List.mem_map.mpr ⟨(18446744073709547256#64, 4352), by simp, by
          rw [BitVec.add_assoc]; rfl⟩
    have step2 := (spots_mono (qs := [low, (0#64, 32)]) linked2 (by simp)).trans delta2
    have held2 := held1.changes (lo := 104) (n := 72) step2 (clearSpot _ _ _ (by decide))
      (by simp [saved])
    have four : Changes (spots sp work) s.mem x.mem := two.trans (spots_cover step2 (by decide))
    have site2 := call2.returned ⟨reply.site.pc, reply.site.top, reply.site.kept,
      reply.site.tls, reply.site.direction⟩
    have hash := reply.stored
    rw [args3 key r.keyArea, args3 root r.rootArea] at hash
    replace obj := (step2.argument (clearSpot sp (32#64) 64 (by decide))).trans obj
    obtain ⟨texts4, globals4, -⟩ := r.later four
    obtain ⟨pcx, rx, fx, mx, fsx⟩ := x
    obtain ⟨xpc, xtop, xkept, xtls, xdf⟩ := site2
    dsimp only at *
    subst xpc xtls
    obtain ⟨-, y, path, call3, c7, c6, c2, c1, c8⟩ := tweakSite (f := fx) (fs := s.fsBase)
      (text texts4) r.room xtop globals4.linked.slotRead globals4.linked.slot
    have old (j : Nat) (mem : j ∈ calleeSaved) (no : j ≠ 15) : rx j = live s.regs sp j := by
      rw [xkept j mem, put_apply, ite_eq_right no, vkept j mem]
    replace c6 : y.regs 6 = out := c6.trans ((old 12 (by decide) (by decide)).trans r.outArg)
    replace c1 : y.regs 1 = sp + 32#64 := c1.trans (old 13 (by decide) (by decide))
    replace c8 : y.regs 8 = sp := c8.trans (xkept 15 (by decide))
    replace c2 : (y.regs 2).truncate 32 = if odd then (1 : BitVec 32) else 0 := by
      rw [c2, old 5 (by decide) (by decide)]
      exact widened _ r.parityArg
    have linked3 := linked call3
    have five := four.trans (spots_mono linked3 (by simp))
    obtain ⟨-, globals5, -, -, args5, -⟩ := r.later five
    have self : Clear (spots sp [low]) sp 32 := by
      simpa using clearSpot (os := [low]) sp (0#64) 32 (by decide)
    replace hash := (linked3.argument self).trans hash
    replace obj := (linked3.argument (clearSpot sp (32#64) 64 (by decide))).trans obj
    refine .code path (XOnly.serve cover
      (XOnly.entry call3 r.room (path.direction.trans xdf) (by decide)) globals5.linked
      (k := .tweak) call3.pc ?_ ?_)
    · refine ⟨c7, ?_, ?_, ?_, ?_, ?_⟩
      · rw [c6]; exact ⟨r.outArea.1, XOnly.below call3 (clear r.outArea).1⟩
      · rw [c2]; cases odd <;> simp
      · rw [c1]; exact ⟨r.room.load _ _ (by decide), XOnly.below call3 object⟩
      · rw [c8]
        exact ⟨r.room.loadTop _ (by decide),
          XOnly.below call3 (self (sp + low.1, low.2) (by simp [spots]))⟩
      · rw [c1]; exact ⟨_, _, lifted, obj⟩
    intro z back3 delta3 effect
    obtain ⟨code, res3, verdict⟩ := effect
    have parity : ((y.regs 2).truncate 32 == 1#32) = odd := by rw [c2]; cases odd <;> decide
    rw [c6, c1, c8, parity, hash, args5 out r.outArea] at verdict
    have result := verdict.agrees rep lifted obj
    have delta4 : Changes (spots sp [low]) y.mem z.mem := by
      have : Changes (spots sp [(low.1, 49152)]) y.mem z.mem := by
        simpa [XOnly.Service.writes, call3.secpScratch, spots] using delta3
      exact spots_cover this (by decide)
    have held3 := held2.changes (lo := 104) (n := 72) (linked3.trans delta4)
      (clearSpot _ _ _ (by decide)) (by simp [saved])
    refine close r (call3.returned back3) (.inl ⟨rfl, ?_⟩)
      (five.trans (spots_mono delta4 (by simp))) held3
    rw [res3, result]
    simp only [decide_eq_true_eq]
    split <;> rfl

end BtcLean.Impl.ISA.X86.CoreTapCheck
