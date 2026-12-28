import BtcLean.Impl.ISA.RV64.CoreTapCheckReply
import BtcLean.Impl.ISA.RV64.CoreTapCheckSites
import BtcLean.Impl.ISA.RV64.XOnlyCall
import BtcLean.Script.Taproot.Tweak

/-!
  # RV64 XOnlyPubKey::CheckTapTweak

  Checked claims:
  * From its entry to its return the function decides whether the output key
    and its parity are those of BIP341 for the internal key and the root.
  * It changes only its stack block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapCheck

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script.Taproot (tweakPubKey tapTweak)
open BtcLean.Secp256k1 (Point parseXOnly)
open Core.SecpParse
open CoreSha (saved)
open Hasher (Env)
open ShaReply (argument)
open StackBlock (Nested spots spots_cover clearSpot)

set_option maxRecDepth 65536

variable {p : Permissions} {lib : Library} {sp cell out key root : Word} {s : State} {odd : Bool}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The ranges of the stack block that change after the prologue. -/
abbrev work : List (Word × Nat) := [XOnly.low, (8#64, 96)]

/-- The memory after the prologue of this call. -/
abbrev begun (s : State) (sp cell : Word) : Memory :=
  framed s.mem sp (readLE s.mem cell 8) s.regs

/-- What the function needs until its return. -/
private theorem Request.later (r : Request p sp cell s out key root odd) {m : Memory}
    (keep : Changes (spots sp work) (begun s sp cell) m) :
    Hasher.Texts codes p m ∧ Env routine p sp m ∧ Kept m sp (readLE s.mem cell 8) s.regs ∧
      XOnly.Globals p block sp cell m ∧ readLE m cell 8 = readLE s.mem cell 8 ∧
      Core.Sha.Buffered m CoreTapTweak.tagged (Core.Bip341.tagPrefix "TapTweak") ∧
      (∀ a, StackBlock.Foreign p.readable block sp a 32 →
        argument m a 32#64 = argument s.mem a 32#64) ∧
      Changes [(sp + block.1, block.2)] s.mem m := by
  have first := framed_changes s.mem sp (readLE s.mem cell 8) s.regs
  have in0 : StackBlock.Within block [(0#64, 192)] := by decide
  have fit : StackBlock.Within block work := by decide
  obtain ⟨g1, same1⟩ := r.globals.after first (r.room.own in0) in0
  obtain ⟨g2, same2⟩ := g1.after keep (r.room.own fit) fit
  have texts := (r.texts.after first (r.room.own in0)).after keep (r.room.own fit)
  refine ⟨texts, by simpa using r.room.env (d := 0) texts routine (by simp) (by decide) (by decide),
    (framed_kept _ _ _ _).after keep ?_, g2, same2.trans same1,
    (r.tag.changes first (r.tagArea.2.clear in0)).changes keep (r.tagArea.2.clear fit),
    fun a area => (keep.argument (area.2.clear fit)).trans (first.argument (area.2.clear in0)), ?_⟩
  · simp only [Hasher.slots, table, List.map_cons, List.map_nil, List.forall_mem_cons]
    exact ⟨clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide),
      clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide),
      clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide), clearSpot _ _ _ (by decide),
      clearSpot _ _ _ (by decide), by simp⟩
  · have one := StackBlock.spots_block (rs := []) (z := block) (by simpa using first) in0
    have two := StackBlock.spots_block (rs := []) (z := block) (by simpa using keep) fit
    exact one.trans two

/-- The guard check and the epilogue return the verdict. -/
private theorem close (r : Request p sp cell s out key root odd) (called ok : Bool) {t : State}
    {g : Nat → Word}
    (h : Hasher.Point routine sp (begun s sp cell) (spots sp work) g
      (if called then 102#64 else 106#64) t) (global : g 19 = cell)
    (rest : ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = s.regs j)
    (res : t.regs (if called then 10 else 15) = if ok then 1 else 0) :
    Served p lib (Reply sp s ok) t := by
  obtain ⟨-, env, held, globals, same, -, -, whole⟩ := r.later h.mem
  obtain ⟨u, path, pc, mem, top, val, kept⟩ := finish called ok h env held global
    ⟨globals.round, globals.guard.1⟩ same r.link rest res
  exact .code path (.done ⟨pc, top.trans r.top.symm, kept, val, mem ▸ whole⟩)

/-- From its entry to its return, RV64 CheckTapTweak decides whether the
output key commits to the internal key and the root. -/
theorem checkTapTweak (sha : lib.Covers (CoreSha.library p))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp cell s out key root odd) :
    Served p lib (Reply sp s (decide (tweakPubKey (argument s.mem key 32#64)
      (argument s.mem root 32#64) = some (odd, argument s.mem out 32#64)))) s := by
  have start : s = ⟨here, s.regs, s.mem⟩ := by
    obtain ⟨pc, regs, mem⟩ := s
    obtain rfl : pc = here := r.pc
    rfl
  have inner {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable block sp a n) :
      Hasher.Foreign routine p sp a n := by
    simpa using h.nested (y := routine.zone) (d := 0) (by decide)
  have env0 : Env routine p sp s.mem := by
    simpa using r.room.env (d := 0) r.texts routine (by simp) (by decide) (by decide)
  have room : XOnly.Room p sp 192 := ⟨r.room.aligned, r.room.read, r.room.write⟩
  obtain ⟨u, path, pc, mem, ra, top, kept, a0, a1, a2⟩ := parseSite env0 r.top
    (inner r.globals.got) r.globals.gotEntry (inner r.globals.guard) r.globals.round
    (inner ⟨r.globals.linked.gotRead, r.globals.table⟩) r.globals.linked.got
    (inner ⟨r.globals.linked.slotRead, r.globals.slot⟩) r.globals.linked.slot
  rw [← start] at path
  have none_ : Changes (spots sp work) (begun s sp cell) u.mem := by rw [mem]; exact Changes.refl
  obtain ⟨-, -, -, globals1, -, -, args1, -⟩ := r.later none_
  have clear {a : Word} {n : Nat} (h : StackBlock.Foreign p.readable block sp a n) :
      DisjointRead (sp + XOnly.low.1) XOnly.low.2 a n ∧ DisjointRead (sp + 40#64) 64 a n :=
    ⟨h.2.clear (os := [XOnly.low]) (by decide) (sp + XOnly.low.1, XOnly.low.2) (by simp [spots]),
      h.2.clear (os := [(40#64, 64)]) (by decide) (sp + 40#64, 64) (by simp [spots])⟩
  have object : DisjointRead (sp + XOnly.low.1) XOnly.low.2 (sp + 40#64) 64 :=
    DisjointRead.atOffsets sp (by decide)
  refine .code path (XOnly.serve cover room globals1.linked (k := .parse) pc top
    (by rw [ra]; decide) ?_ ?_)
  · refine ⟨a0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a1]; exact room.store _ _ (by decide)
    · rw [a1]; exact room.load _ _ (by decide)
    · rw [a1]; exact XOnly.below top object
    · rw [a2, r.keyArg]; exact ⟨r.keyArea.1, XOnly.below top (clear r.keyArea).1⟩
    · rw [a1, a2, r.keyArg]; exact (clear r.keyArea).2
  intro v back delta effect
  obtain ⟨code, res, good⟩ := effect
  have ranges : XOnly.Service.writes u .parse = spots sp [XOnly.low, (40#64, 64)] := by
    simp [XOnly.Service.writes, XOnly.scratch, top, XOnly.low_eq, a1, spots]
  rw [ranges] at delta
  rw [a1, a2, r.keyArg, args1 key r.keyArea] at good
  have pt : Hasher.Point routine sp (begun s sp cell) (spots sp work) (live s.regs sp cell)
      68#64 v := ⟨back.pc.trans ra, back.top.trans top,
    fun j at_ => (back.kept j at_).trans (kept j at_), none_.trans (spots_cover delta (by decide))⟩
  have rest (g : Nat → Word) (same : g = live s.regs sp cell ∨
      g = put (live s.regs sp cell) 23 (sp + 8#64)) :
      ∀ j ∈ saved, j ∉ table.map Prod.snd → g j = s.regs j := by
    intro j _ no
    simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or] at no
    rcases same with rfl | rfl <;> simp [put, live, no]
  obtain ⟨texts2, env2, -, globals2, -, tag2, args2, -⟩ := r.later pt.mem
  cases lifted : parseXOnly (argument s.mem key 32#64) with
  | none =>
    obtain rfl := good.zero_iff.mpr lifted
    obtain ⟨w, path, h, -, val⟩ := parseFailed pt env2 res
    have bad : tweakPubKey (argument s.mem key 32#64) (argument s.mem root 32#64) = none := by
      simp [tweakPubKey, lifted]
    rw [bad]
    exact .code path (close r false false h rfl (rest _ (.inl rfl)) val)
  | some point =>
    have ok : code = 1 := by rw [good.1, xonlyCode, lifted]; rfl
    subst ok
    have obj := good.represents lifted
    obtain ⟨w, path, wpc, wmem, wra, wtop, wkept, b0, b1, b2⟩ := hashSite pt env2 res
      r.keyArg r.rootArg
    rw [← wmem] at texts2 globals2 tag2 args2 obj
    have fit : Nested block CoreTapTweak.routine.zone 18446744073709551344#64 := by decide
    have call : CoreTap.Request CoreTapTweak.routine "TapTweak" CoreTapTweak.tagged p
        (sp + 18446744073709551344#64) cell w (sp + 8#64) := by
      refine {
        pc := wpc
        top := ?_
        env := r.room.env texts2 CoreTapTweak.routine (by simp) fit (by decide)
        link := by rw [wra]; decide
        destArg := b0
        tagArea := r.tagArea.nested fit
        tag := tag2
        got := r.globals.got.nested fit
        gotEntry := globals2.gotEntry
        guard := r.globals.guard.nested fit
        round := r.globals.round
        write := Hasher.Room.part r.room.write _ _ (by decide)
        dest := ⟨Hasher.Room.part r.room.read _ _ (by decide), ?_⟩
        apart := r.globals.guard.2.clear (os := [(8#64, 32)]) (by decide) (sp + 8#64, 32)
          (by simp [spots]) }
      · rw [wtop, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
      · unfold StackBlock.Away
        rw [BitVec.add_assoc]
        exact DisjointRead.atOffsets sp (by decide)
    have local_ {a : Word} (h : StackBlock.Foreign p.readable block sp a 32) :
        DisjointRead (sp + 8#64) 32 a 32 :=
      h.2.clear (os := [(8#64, 32)]) (by decide) (sp + 8#64, 32) (by simp [spots])
    refine .code path (((CoreTapTweak.computeTapTweakHash call b1 b2 r.some
      (r.keyArea.nested fit) (r.rootArea.nested fit) (local_ r.keyArea)
      (local_ r.rootArea)).widen sha).bind fun x reply => ?_)
    have delta2 : Changes (spots sp [XOnly.low, (8#64, 32)]) w.mem x.mem := by
      refine spots_cover (os := [(8#64, 32), (18446744073709547248#64, 4368)]) ?_ (by decide)
      refine reply.mem.mono fun q mem => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · simp [spots]
      · refine List.mem_map.mpr ⟨(18446744073709547248#64, 4368), by simp, ?_⟩
        rw [BitVec.add_assoc]
        rfl
    have pt2 : Hasher.Point routine sp (begun s sp cell) (spots sp work)
        (put (live s.regs sp cell) 23 (sp + 8#64)) 86#64 x :=
      ⟨reply.pc.trans wra, reply.top.trans wtop,
        fun j at_ => (reply.kept j at_).trans (wkept j at_),
        (wmem ▸ pt.mem).trans (spots_cover delta2 (by decide))⟩
    obtain ⟨-, env3, -, globals3, -, -, args3, -⟩ := r.later pt2.mem
    have hash := reply.stored
    rw [args2 key r.keyArea, args2 root r.rootArea] at hash
    replace obj := (delta2.argument (clearSpot sp (40#64) 64 (by decide))).trans obj
    obtain ⟨y, path, ypc, ymem, yra, ytop, ykept, c0, c1, c2, c3, c4⟩ := tweakSite pt2 env3
      r.outArg r.parityArg rfl rfl rfl globals3.linked.slotRead globals3.linked.slot
    rw [← ymem] at globals3 args3 hash obj
    refine .code path (XOnly.serve cover room globals3.linked (k := .tweak) ypc ytop
      (by rw [yra]; decide) ?_ ?_)
    · refine ⟨c0, ?_, ?_, ?_, ?_, ?_⟩
      · rw [c1]; exact ⟨r.outArea.1, XOnly.below ytop (clear r.outArea).1⟩
      · rw [c2]; cases odd <;> simp
      · rw [c3]; exact ⟨room.load _ _ (by decide), XOnly.below ytop object⟩
      · rw [c4]
        exact ⟨room.load _ _ (by decide),
          XOnly.below ytop (DisjointRead.atOffsets sp (by decide))⟩
      · rw [c3]; exact ⟨_, _, lifted, obj⟩
    intro z back3 delta3 effect
    obtain ⟨code, res3, verdict⟩ := effect
    have parity : (y.regs 12 == 1) = odd := by rw [c2]; cases odd <;> decide
    rw [c1, c3, c4, parity, hash, args3 out r.outArea] at verdict
    have result := verdict.agrees rep lifted obj
    have ranges3 : XOnly.Service.writes y .tweak = spots sp [XOnly.low] := by
      simp [XOnly.Service.writes, XOnly.scratch, ytop, XOnly.low_eq, spots]
    rw [ranges3, ymem] at delta3
    refine close r true _ (g := put (live s.regs sp cell) 23 (sp + 8#64))
      ⟨back3.pc.trans yra, back3.top.trans ytop,
        fun j at_ => (back3.kept j at_).trans (ykept j at_),
        pt2.mem.trans (delta3.mono (by simp [spots]))⟩ rfl (rest _ (.inr rfl)) ?_
    change z.regs 10 = _
    rw [res3, result]
    simp only [decide_eq_true_eq]
    split <;> rfl

end BtcLean.Impl.ISA.RV64.CoreTapCheck
