import BtcLean.Impl.ISA.X86.XOnlyGlobals
import BtcLean.Impl.ISA.X86.XOnlyVerifyBlocks
import BtcLean.Impl.ISA.X86.XOnlyVerifyReply
import BtcLean.Impl.ISA.X86.XOnlyVerifyRequest

/-!
  # x86-64 XOnlyPubKey::VerifySchnorr checks a BIP340 signature

  The method parses the 32 bytes of the key and verifies the signature
  with the parsed object. A key that does not lift gives false without a
  second call.

  Checked claims:
  * AL is the verdict of the curve specification for the three inputs.
  * Only the stack block changes, and the caller's registers are
    restored.
-/

namespace BtcLean.Impl.ISA.X86.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1 (Point Schnorr.verify parseXOnly)
open Core.SecpParse
open Eval.WitnessHash (codeAway)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Foreign Away spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp key msg sig a : Word} {s : State} {n : Nat}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {m heap : Memory}

private theorem own (r : VerifyRequest p sp s key msg sig) {os : List (Word × Nat)}
    (fit : StackBlock.Within verifyZone os) : ∀ q ∈ spots sp os, UserSpan p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  have := r.room.write.field (o.1 - low.1).toNat o.2 (fit o inside)
  rwa [low_eq, StackBlock.rebase verifyZone] at this

private theorem outside (h : Away verifyZone sp a n) :
    DisjointRead (sp - BitVec.ofNat 64 49160) 49264 a n := by
  rw [show sp - BitVec.ofNat 64 49160 = sp + low.1 from low_eq sp]
  exact h

private theorem mapped (r : VerifyRequest p sp s key msg sig) {os : List (Word × Nat)}
    (keep : Changes (spots sp os) s.mem heap) (fit : StackBlock.Within verifyZone os) :
    VerifyText p heap :=
  ⟨keep.mapped (fun q mem => codeAway (own r fit q mem) r.text.2) r.text.1, r.text.2⟩

/-- The verdict is in place, and the saved values are intact. -/
private theorem finished (r : VerifyRequest p sp s key msg sig) {t : State} {q : Nat → Word}
    {site : Word} {ok : Bool} (call : CallSite sp s.fsBase q site t)
    (live : q 13 = s.regs 13 ∧ q 14 = s.regs 14 ∧ q 15 = s.regs 15)
    (path : site = verifyBase + 95 ∧
        (t.regs 0).truncate 32 = (if ok then (1 : BitVec 32) else 0) ∨
      site = verifyBase + 61 ∧ (t.regs 0).truncate 32 = 0 ∧ ok = false)
    (keep : Changes (spots sp [low, (0#64, 104)]) s.mem t.mem)
    (saved : Slots t.mem sp (verifySaved s.regs (readLE s.mem (s.fsBase + 40#64) 8)
      (readLE s.mem (sp + 104#64) 8))) : Served p lib (VerifyReply sp s ok) t := by
  have fit : StackBlock.Within verifyZone [low, (0#64, 104)] := by decide
  have text := mapped r keep fit
  have same := (r.globals.after keep (own r fit) fit).2
  have whole : Changes [(sp + low.1, low.2 + 104)] s.mem t.mem :=
    StackBlock.spots_block (rs := []) (z := verifyZone) (by simpa using keep) fit
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := t
  obtain ⟨pc, top, kept, tls, df⟩ := call
  dsimp only at *
  subst pc tls
  obtain ⟨-, u, path1, pc1, tls1, mem1, top1, kept1, bit⟩ :=
    verifyBit (p := p) (f := f0) (fs := s.fsBase) text path
  obtain ⟨pc1', r1, f1, m1, fs1⟩ := u
  dsimp only at *
  subst pc1 tls1 mem1
  have old (j : Nat) (mem : j ∈ calleeSaved) : r1 j = q j := (kept1 j mem).trans (kept j mem)
  obtain ⟨-, v, path2, pc2, top2, kept2, tls2, mem2, val⟩ := verifyLeave (f := f1) text r.room
    (top1.trans top) r.globals.guard.1 same saved r.link
    ⟨(old 13 (by decide)).trans live.1, (old 14 (by decide)).trans live.2.1,
      (old 15 (by decide)).trans live.2.2⟩
  refine .code (path1.trans path2) (.done ⟨⟨?_, ?_, kept2, tls2,
    path2.direction.trans (path1.direction.trans df)⟩, ?_, mem2 ▸ whole⟩)
  · rw [pc2, r.top]
  · rw [top2, r.top, BitVec.add_assoc]
    rfl
  · rw [val]
    exact bit

/-- From its entry to its return, x86-64 XOnlyPubKey::VerifySchnorr
computes the BIP340 verdict. -/
theorem verifySchnorr (cover : lib.Covers (library p encode)) (rep : Faithful encode pair)
    (r : VerifyRequest p sp s key msg sig) :
    Served p lib (VerifyReply sp s (Schnorr.verify (argument s.mem key 32#64)
      (argument s.mem msg 32#64) (argument s.mem sig 64#64))) s := by
  have start : s = ⟨verifyBase, s.regs, s.flags, s.mem, s.fsBase⟩ := by
    obtain ⟨pc, regs, flags, mem, seg⟩ := s
    obtain rfl : pc = verifyBase := r.pc
    rfl
  obtain ⟨-, u, path, m1, call, a7, a6, a2, first, saved⟩ := verifyEnter (g := s.regs)
    (f := s.flags) r.text r.room r.top (fun _ _ => rfl) r.lenArg r.globals.guard.1
    (outside r.globals.guard.2) rfl rfl r.globals.linked.slotRead (outside r.globals.slot)
    r.globals.linked.slot
  rw [← start] at path
  have dir := path.direction.trans r.direction
  have link (m : Memory) (v : Word) : Changes (spots sp [low]) m
      (BtcLean.Impl.Btcd.RiscV.storeLE 8 m (sp - 8) v) := by
    rw [linkSlot_eq]
    exact StackBlock.spotStore (r := low) (by simp) (by decide) m v
  have linked1 : Changes (spots sp [low]) m1 u.mem := call.mem ▸ link _ _
  have one : Changes (spots sp [low, (0#64, 104)]) s.mem u.mem :=
    (spots_cover first (by decide)).trans (StackBlock.spots_mono linked1 (by simp))
  have fit : StackBlock.Within verifyZone [low, (0#64, 104)] := by decide
  have linkedU := (r.globals.after one (own r fit) fit).1
  have clear {a : Word} {n : Nat} (h : Foreign (user p) verifyZone sp a n) :
      DisjointRead (sp + low.1) low.2 a n ∧ DisjointRead sp 64 a n := by
    refine ⟨h.2.clear (os := [low]) (by decide) (sp + low.1, low.2) (by simp [spots]), ?_⟩
    simpa using h.2.clear (os := [(0#64, 64)]) (by decide) (sp + 0#64, 64) (by simp [spots])
  have object : DisjointRead (sp + low.1) low.2 sp 64 := by
    simpa using DisjointRead.atOffsets sp (count := 64) (width := low.2) (dst := low.1)
      (src := 0#64) (by decide)
  refine .code path (serve cover (entry call r.room dir (by decide)) linkedU.linked (k := .parse)
    call.pc ?_ ?_)
  · refine ⟨a7, ?_, ?_, ?_, ?_⟩
    · rw [a6]; exact r.room.storeTop _ (by decide)
    · rw [a6]; exact below call object
    · rw [a2, r.keyArg]; exact ⟨r.keyArea.1, below call (clear r.keyArea).1⟩
    · rw [a6, a2, r.keyArg]; exact (clear r.keyArea).2
  intro v back delta effect
  obtain ⟨code, res, good⟩ := effect
  have scratch {u : State} {g : Nat → Word} {m : Memory} {pc back : Word}
      (call : Calling sp s.fsBase g m pc back u) : ∀ q ∈ [secpScratch u], ∃ r ∈ [low],
        q = (sp + r.1, 49152) := by
    intro q mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨low, by simp, call.secpScratch⟩
  have delta1 : Changes (spots sp [low, (0#64, 64)]) u.mem v.mem := by
    have : Changes (spots sp [(low.1, 49152), (0#64, 64)]) u.mem v.mem := by
      simpa [Service.writes, call.secpScratch, a6, spots] using delta
    exact spots_cover this (by decide)
  have step1 : Changes (spots sp [low, (0#64, 64)]) m1 v.mem :=
    (StackBlock.spots_mono linked1 (by simp)).trans delta1
  have saved1 := saved.changes (lo := 72) (n := 40) step1 (clearSpot _ _ _ (by decide))
    (by simp [verifySaved])
  have two : Changes (spots sp [low, (0#64, 104)]) s.mem v.mem :=
    one.trans (spots_cover delta1 (by decide))
  rw [a6, a2, r.keyArg, one.argument (r.keyArea.2.clear fit)] at good
  have site := call.returned back
  cases lifted : parseXOnly (argument s.mem key 32#64) with
  | none =>
    obtain rfl := good.zero_iff.mpr lifted
    rw [verify_eq_false lifted]
    exact finished r site ⟨rfl, rfl, rfl⟩ (.inr ⟨rfl, res, rfl⟩) two saved1
  | some point =>
    have ok : code = 1 := by rw [good.1, xonlyCode, lifted]; rfl
    subst ok
    have obj := good.represents lifted
    have linked2 := (r.globals.after two (own r fit) fit).1.linked
    obtain ⟨pcv, rv, fv, mv, fsv⟩ := v
    obtain ⟨vpc, vtop, vkept, vtls, vdf⟩ := site
    dsimp only at *
    subst vpc vtls
    obtain ⟨-, w, path, call2, b7, b6, b2, b1, b8⟩ := verifyCall (f := fv) (mapped r two fit)
      r.room vtop res (vkept 3 (by decide)) linked2.slotRead linked2.slot
    have dir2 := path.direction.trans vdf
    have h6 : rv 12 = sig := (vkept 12 (by decide)).trans r.sigArg
    have h2 : rv 5 = msg := (vkept 5 (by decide)).trans r.msgArg
    have linked3 : Changes (spots sp [low]) mv w.mem := call2.mem ▸ link _ _
    have three : Changes (spots sp [low, (0#64, 104)]) s.mem w.mem :=
      two.trans (StackBlock.spots_mono linked3 (by simp))
    have clearObj : Clear (spots sp [low]) sp 64 := by
      intro q mem
      obtain rfl : q = (sp + low.1, low.2) := by simpa [spots] using mem
      exact object
    have obj2 : argument w.mem sp 64#64 = (encode point).toList :=
      (linked3.argument clearObj).trans obj
    refine .code path (serve cover (entry call2 r.room dir2 (by decide))
      (r.globals.after three (own r fit) fit).1.linked (k := .verify) call2.pc ?_ ?_)
    · refine ⟨b7, ?_, ?_, b1, ?_, ?_⟩
      · rw [b6, h6]; exact ⟨r.sigArea.1, below call2 (clear r.sigArea).1⟩
      · rw [b2, h2]; exact ⟨r.msgArea.1, below call2 (clear r.msgArea).1⟩
      · rw [b8]; exact ⟨r.room.loadTop _ (by decide), below call2 object⟩
      · rw [b8]; exact ⟨_, _, lifted, obj2⟩
    intro x back2 delta2 effect
    obtain ⟨code, res2, verdict⟩ := effect
    have msgSame : argument w.mem msg 32#64 = argument s.mem msg 32#64 :=
      three.argument (r.msgArea.2.clear fit)
    have sigSame : argument w.mem sig 64#64 = argument s.mem sig 64#64 :=
      three.argument (r.sigArea.2.clear fit)
    rw [b6, h6, b2, h2, b8, msgSame, sigSame] at verdict
    have result := verdict.agrees rep lifted obj2
    have delta3 : Changes (spots sp [low]) w.mem x.mem := by
      have : Changes (spots sp [(low.1, 49152)]) w.mem x.mem := by
        simpa [Service.writes, call2.secpScratch, spots] using delta2
      exact spots_cover this (by decide)
    have saved2 := saved1.changes (lo := 72) (n := 40) (linked3.trans delta3)
      (clearSpot _ _ _ (by decide)) (by simp [verifySaved])
    refine finished r (call2.returned back2)
      ⟨vkept 13 (by decide), vkept 14 (by decide), vkept 15 (by decide)⟩ (.inl ⟨rfl, ?_⟩)
      (three.trans (StackBlock.spots_mono delta3 (by simp))) saved2
    rw [res2, result]
    split <;> rfl

end BtcLean.Impl.ISA.X86.XOnly
