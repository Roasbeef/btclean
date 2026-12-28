import BtcLean.Impl.ISA.RV64.XOnlyCall
import BtcLean.Impl.ISA.RV64.XOnlyGlobals
import BtcLean.Impl.ISA.RV64.XOnlyVerifyFrame
import BtcLean.Impl.ISA.RV64.XOnlyVerifyReply
import BtcLean.Impl.ISA.RV64.XOnlyVerifyRequest

/-!
  # RV64 XOnlyPubKey::VerifySchnorr checks a BIP340 signature

  The method parses the 32 bytes of the key into a local object and
  verifies the signature with it.

  Checked claims:
  * The method returns the reference verdict on the bytes at its three
    pointers.
  * It changes nothing outside its stack.
-/

namespace BtcLean.Impl.ISA.RV64.XOnly

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Secp256k1 (Point Schnorr.verify parseXOnly)
open Core.SecpParse
open CoreSha (saved)
open Hasher (Env Point)
open ShaReply (argument)
open StackBlock (Foreign Away spots clearSpot spots_cover)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell key msg sig a : Word} {s : State} {n : Nat}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64} {m heap : Memory}

private theorem own (r : VerifyRequest p sp cell s key msg sig) {os : List (Word × Nat)}
    (fit : StackBlock.Within verifyZone os) : ∀ q ∈ spots sp os, Span p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact r.room.store o.1 o.2 (fit o inside)

/-- The method and its calls have written only in the block, and the saved
values are in place. -/
private theorem finished (r : VerifyRequest p sp cell s key msg sig) {t : State} {g : Nat → Word}
    (live : g = verifyLive s.regs sp msg cell) (called : Bool) (ok : Bool)
    (h : Point verifyRoutine sp (verifyFramed s.mem sp (readLE s.mem cell 8) s.regs)
      (spots sp [low, (24#64, 64)]) g (if called then 86#64 else 90#64) t)
    (res : t.regs 10 = if ok then 1 else 0) :
    Served p lib (VerifyReply sp s ok) t := by
  have first := verifyFramed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have whole : Changes [(sp + low.1, low.2 + 144)] s.mem t.mem := by
    have one := StackBlock.spots_block (rs := []) (z := verifyZone) (by simpa using first)
      (by decide)
    have two := StackBlock.spots_block (rs := []) (z := verifyZone) (by simpa using h.mem)
      (by decide)
    exact one.trans two
  have env1 := r.env.after first (own r (by decide))
  have env2 := env1.after h.mem (own r (by decide))
  have kept := verifyFramed_kept s.mem sp (readLE s.mem cell 8) s.regs
  have held := kept.1.after h.mem (by
    simp only [Hasher.slots, verifyTable, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide),
      clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide),
      clearSpot _ _ _ (by decide), by simp⟩)
  have same : readLE t.mem cell 8 = readLE s.mem cell 8 :=
    whole.read (Clear.single r.globals.guard.2)
  obtain ⟨u, path, pt, mem, val⟩ := guardSite called h env2 held.guard
    (by rw [live]; rfl) ⟨r.globals.round, r.globals.guard.1⟩ same ok res
  obtain ⟨before, v, more, -, last, pc, vmem, top, out, regs⟩ := verifyLeave pt
    (mem ▸ env2) (mem ▸ held) r.link (by
      intro j _ no
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at no
      simp [live, verifyLive, no])
  refine .code (path.trans (more.tail last)) (.done ⟨pc, top.trans r.top.symm, regs,
    out.trans val, ?_⟩)
  rw [vmem, mem]
  exact whole

/-- From its entry to its return, RV64 XOnlyPubKey::VerifySchnorr computes
the BIP340 verdict. -/
theorem verifySchnorr (cover : lib.Covers (library p encode)) (rep : Faithful encode pair)
    (r : VerifyRequest p sp cell s key msg sig) :
    Served p lib (VerifyReply sp s (Schnorr.verify (argument s.mem key 32#64)
      (argument s.mem msg 32#64) (argument s.mem sig 64#64))) s := by
  have start : s = ⟨verifyBase, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = verifyBase := r.pc
    rfl
  have fit : StackBlock.Nested verifyZone verifyRoutine.zone 0 := by decide
  have inner {a : Word} {n : Nat} (h : Foreign p.readable verifyZone sp a n) :
      Hasher.Foreign verifyRoutine p sp a n := by
    simpa using h.nested fit
  have first := verifyFramed_changes s.mem sp (readLE s.mem cell 8) s.regs
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2⟩ := parseSite r.env r.top r.lenArg
    (inner r.globals.got) r.globals.gotEntry (inner r.globals.guard) r.globals.round
    (inner ⟨r.globals.linked.gotRead, r.globals.table⟩) r.globals.linked.got
    (inner ⟨r.globals.linked.slotRead, r.globals.slot⟩) r.globals.linked.slot
  rw [← start] at path
  have one : Changes (spots sp [(0#64, 144)]) s.mem u.mem := mem ▸ first
  have linked1 := (r.globals.after one (own r (by decide)) (by decide)).1
  have clear {a : Word} {n : Nat} (h : Foreign p.readable verifyZone sp a n) :
      DisjointRead (sp + low.1) low.2 a n ∧ DisjointRead (sp + 24#64) 64 a n :=
    ⟨h.2.clear (os := [low]) (by decide) (sp + low.1, low.2) (by simp [spots]),
      h.2.clear (os := [(24#64, 64)]) (by decide) (sp + 24#64, 64) (by simp [spots])⟩
  have object : DisjointRead (sp + low.1) low.2 (sp + 24#64) 64 :=
    DisjointRead.atOffsets sp (by decide)
  refine .code path (serve cover r.room linked1.linked (k := .parse) pc top
    (by rw [ra]; decide) ?_ ?_)
  · refine ⟨a0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a1]; exact r.room.store _ _ (by decide)
    · rw [a1]; exact r.room.load _ _ (by decide)
    · rw [a1]; exact below top object
    · rw [a2, r.keyArg]; exact ⟨r.keyArea.1, below top (clear r.keyArea).1⟩
    · rw [a1, a2, r.keyArg]; exact (clear r.keyArea).2
  intro v back delta effect
  obtain ⟨code, res, good⟩ := effect
  have ranges : Service.writes u .parse = spots sp [low, (24#64, 64)] := by
    simp [Service.writes, scratch, top, low_eq, a1, spots]
  rw [ranges] at delta
  rw [a1, a2, r.keyArg, one.argument (r.keyArea.2.clear (by decide))] at good
  have pt : Point verifyRoutine sp (verifyFramed s.mem sp (readLE s.mem cell 8) s.regs)
      (spots sp [low, (24#64, 64)]) (verifyLive s.regs sp msg cell) 62#64 v :=
    ⟨back.pc.trans ra, back.top.trans top, fun j at_ => by
      rw [back.kept j at_, kept j at_, r.msgArg], mem ▸ delta⟩
  have env1 := r.env.after one (own r (by decide))
  have env2 := env1.after delta (own r (by decide))
  cases lifted : parseXOnly (argument s.mem key 32#64) with
  | none =>
    obtain rfl := good.zero_iff.mpr lifted
    obtain ⟨w, path, h, -, val⟩ := parseFailed pt env2 res
    rw [verify_eq_false lifted]
    exact .code path (finished r rfl false false h val)
  | some point =>
    have ok : code = 1 := by rw [good.1, xonlyCode, lifted]; rfl
    subst ok
    have obj := good.represents lifted
    have linked2 := (linked1.after delta (own r (by decide)) (by decide)).1.linked
    have two : Changes (spots sp [low, (0#64, 144)]) s.mem v.mem :=
      (one.mono (by simp [spots])).trans (spots_cover delta (by decide))
    have slotOf := (verifyFramed_kept s.mem sp (readLE s.mem cell 8) s.regs).2
    rw [← mem] at slotOf
    have sigSlot : readLE v.mem (sp + 0#64) 8 = sig :=
      (delta.read (clearSpot _ _ _ (by decide))).trans (slotOf.trans r.sigArg)
    obtain ⟨w, path, wpc, wmem, wra, wtop, wkept, b0, b1, b2, b3, b4⟩ := verifySite
      (msg := msg) pt env2 res rfl rfl rfl sigSlot linked2.slotRead linked2.slot
    rw [← wmem] at two obj linked2
    refine .code path (serve cover r.room linked2 (k := .verify) wpc wtop
      (by rw [wra]; decide) ?_ ?_)
    · refine ⟨b0, ?_, ?_, b3, ?_, ?_⟩
      · rw [b1]; exact ⟨r.sigArea.1, below wtop (clear r.sigArea).1⟩
      · rw [b2]; exact ⟨r.msgArea.1, below wtop (clear r.msgArea).1⟩
      · rw [b4]; exact ⟨r.room.load _ _ (by decide), below wtop object⟩
      · rw [b4]; exact ⟨_, _, lifted, obj⟩
    intro x back2 delta2 effect
    obtain ⟨code, res2, verdict⟩ := effect
    have away : StackBlock.Within verifyZone [low, (0#64, 144)] := by decide
    have msgSame : argument w.mem msg 32#64 = argument s.mem msg 32#64 :=
      two.argument (r.msgArea.2.clear away)
    have sigSame : argument w.mem sig 64#64 = argument s.mem sig 64#64 :=
      two.argument (r.sigArea.2.clear away)
    rw [b1, b2, b4, msgSame, sigSame] at verdict
    have result := verdict.agrees rep lifted obj
    have ranges2 : Service.writes w .verify = spots sp [low] := by
      simp [Service.writes, scratch, wtop, low_eq, spots]
    rw [ranges2, wmem] at delta2
    refine finished r rfl true _ ⟨back2.pc.trans wra, back2.top.trans wtop,
      fun j at_ => (back2.kept j at_).trans (wkept j at_),
      pt.mem.trans (delta2.mono (by simp [spots]))⟩ ?_
    rw [res2, result]
    split <;> rfl

end BtcLean.Impl.ISA.RV64.XOnly
