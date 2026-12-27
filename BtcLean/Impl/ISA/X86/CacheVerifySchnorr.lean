import BtcLean.Impl.ISA.X86.CacheVerifySchnorrBelow
import BtcLean.Impl.ISA.X86.CacheVerifySchnorrMain

/-!
  # The Schnorr verifier of Core's caching checker on x86-64

  CachingTransactionSignatureChecker::VerifySchnorrSignature accepts a
  signature that the cache has and verifies every other signature.

  Checked claims:
  * After a miss the base class gives the BIP340 verdict.
  * The function returns true exactly when the cache has the entry of the
    signature or the BIP340 verdict is true.
  * It changes only its stack and the marks of the cache.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Schnorr.verify)
open CacheVerify (block owned Held)
open Core (CacheSeat)
open Core.SecpParse (Faithful)
open Hasher (user)
open ShaReply (argument)
open StackBlock (Foreign Nested Within spots)

set_option maxRecDepth 65536

/-- The return of the function with the verdict `ok`. -/
structure Answer (sp : Word) (s : State) (idle : List (Word × Nat)) (ok : Bool) (u : State) :
    Prop where
  /-- The caller goes on with its registers. -/
  site : CallSite (sp + 112#64) s.fsBase s.regs (readLE s.mem (sp + 104#64) 8) u
  /-- AL is the verdict. -/
  result : (u.regs 0).truncate 8 = if ok then 1#8 else 0#8
  /-- Only the stack block and the marks of the cache change. -/
  mem : Changes (spots sp [deep] ++ idle) s.mem u.mem

variable {p : Permissions} {lib : Library} {sp this data pub hash : Word} {m heap : Memory}
  {s v : State} {g : Nat → Word} {post : State → Prop} {seat : CacheSeat} {cache : SignatureCache}
    {digest key sig : List UInt8}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- Listed offsets lie in the block. -/
private theorem deep_part {o : Word} {n : Nat} (fit : Within deep [(o, n)]) :
    Part (sp + o, n) (sp + deep.1, deep.2) := by
  have := Part.at_ (s := (sp + deep.1, deep.2)) (o - deep.1) n (fit (o, n) (by simp))
  rwa [BitVec.add_assoc, BitVec.add_comm deep.1, BitVec.sub_add_cancel] at this

/-- The part of the block below the frame. -/
abbrev under : Word × Nat := (deep.1, 49272)

/-- It has no common byte with the frame. -/
theorem under_frame : Apart (sp + under.1, under.2) (sp, 112) := by
  have := Apart.behind (a := sp + deep.1) (n := 112) (k := 49272) 49272#64 (by decide) (by decide)
  rw [BitVec.add_assoc] at this
  simpa using this.symm

/-- A caller range misses it. -/
theorem under_away {a : Word} {n : Nat} (away : StackBlock.Away deep sp a n) :
    Apart (sp + under.1, under.2) (a, n) :=
  (Apart.of_reads (r := (a, n)) away).mono (.head (by decide))

/-- After a miss, the base class returns to the function with the verdict of
BIP340. -/
theorem Request.based (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp s seat cache this data pub hash digest key sig)
    (b : Below p sp s.fsBase s.mem seat.idle this data pub hash) (size : sig.length = 64)
    (call : Calling sp s.fsBase g heap coreAMD64VerifySchnorrSignatureBase (here + 180#64) v)
    (direction : v.directionFlag = false)
    (sigArg : v.regs 6 = data) (lenArg : v.regs 2 = word sig.length)
    (keyArg : v.regs 1 = pub) (hashArg : v.regs 8 = hash)
    (change : Changes (spots sp [owned 104] ++ seat.idle) s.mem v.mem)
    (next : ∀ w, CallSite sp s.fsBase g (here + 180#64) w →
      (w.regs 0).truncate 8 = (if Schnorr.verify key digest sig then 1#8 else 0#8) →
        Changes (spots sp [under]) v.mem w.mem → Served p lib post w) :
    Served p lib post v := by
  have writes : ∀ q ∈ spots sp [owned 104] ++ seat.idle, UserSpan p.writable q.1 q.2 :=
    fun q mem => (List.mem_append.mp mem).elim (CacheVerify.own r.room (by decide) q)
      (r.held.idleOwn q)
  have inBlock : Within deep [owned 104] := by decide
  have clear {a : Word} {n : Nat} (away : StackBlock.Away deep sp a n)
      (idle : Clear seat.idle a n) : Clear (spots sp [owned 104] ++ seat.idle) a n :=
    fun q mem => (List.mem_append.mp mem).elim (away.clear inBlock q) (idle q)
  have moved {k : Word} {code : Array (BitVec 8)} {a : Memory} {c : Memory}
      {rs : List (Word × Nat)} (keep : Changes rs a c)
      (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2)
      (h : Mapped k code a ∧ UserSpan p.executable k code.size) :
      Mapped k code c ∧ UserSpan p.executable k code.size :=
    ⟨keep.mapped (fun r mem => Eval.WitnessHash.codeAway (own r mem) h.2) h.1, h.2⟩
  obtain ⟨globals1, same1⟩ := b.globals.survive change writes
    ⟨clear b.globals.slot b.idleContext.slot, clear b.globals.context b.idleContext.context⟩
    (clear b.globals.guard.2 r.held.idleGuard)
  have start : v = ⟨coreAMD64VerifySchnorrSignatureBase, v.regs, v.flags, v.mem, s.fsBase⟩ := by
    have pc := call.pc
    have tls := call.tls
    obtain ⟨pc', regs, flags, mem, seg⟩ := v
    obtain rfl : pc' = coreAMD64VerifySchnorrSignatureBase := pc
    obtain rfl : seg = s.fsBase := tls
    rfl
  have low8 : sp - 8 = sp + 18446744073709551608#64 := Eval.WitnessHash.link_eq sp
  have shift : sp + 18446744073709551584#64 + 24#64 = sp - 8 := by
    rw [low8, BitVec.add_assoc]; rfl
  have bare : sp + 18446744073709551584#64 - BitVec.ofNat 64 0 = sp + 18446744073709551584#64 :=
    BitVec.sub_zero _
  have small : StackRoom p 0 24 8 (sp + 18446744073709551584#64) :=
    ⟨b.room.vector _ (by decide), by rw [bare]; exact b.room.load _ _ (by decide),
      by rw [bare]; exact b.room.store _ _ (by decide)⟩
  obtain ⟨-, u, path, passed, a7, a6, a2, a1⟩ := CacheBase.schnorrPassed (r := v.regs)
    (f := v.flags) (fs := s.fsBase) (moved change writes b.base) small
    (call.top.trans shift.symm) b.globals.guard.1 (by
      rw [bare]
      exact b.globals.guard.2.clear (os := [(18446744073709551584#64, 32)]) (by decide)
        (sp + 18446744073709551584#64, 32) (by simp [spots]))
  rw [← start] at path
  have step1 : Changes (spots sp [(18446744073709551584#64, 24)]) v.mem u.mem := by
    have := passed.mem
    simpa only [spots, List.map_cons, List.map_nil, BitVec.add_zero] using this
  have own1 : ∀ q ∈ spots sp [(18446744073709551584#64, 24)], UserSpan p.writable q.1 q.2 :=
    b.room.spots (by decide)
  have in1 : Within deep [(18446744073709551584#64, 24)] := by decide
  obtain ⟨globals2, -⟩ := globals1.after step1 own1 in1
  have deepFit : Nested deep XOnly.verifyZone 18446744073709551504#64 := by decide
  have same {a : Word} {n : Word} (area : Foreign (user p) deep sp a n.toNat)
      (idle : Clear seat.idle a n.toNat) : argument u.mem a n = argument s.mem a n :=
    (step1.argument (area.2.clear in1)).trans (change.argument (clear area.2 idle))
  have shift2 : sp + 18446744073709551504#64 + 104#64 = sp - 8 := by
    rw [low8, BitVec.add_assoc]; rfl
  have bottom : sp + 18446744073709551504#64 - BitVec.ofNat 64 XOnly.low.2 = sp + deep.1 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have linked : readLE u.mem (sp - 8) 8 = here + 180#64 := by
    have : readLE u.mem (sp - 8) 8 = readLE v.mem (sp - 8) 8 := by
      rw [low8]
      exact step1.read (StackBlock.clearSpot sp _ 8 (by decide))
    rw [this, ← call.top, call.link]
  have top2 : u.regs 4 = sp - 8 := passed.top.trans shift
  have request : XOnly.VerifyRequest p (sp + 18446744073709551504#64) u pub hash data := {
    pc := passed.pc
    top := top2.trans shift2.symm
    direction := path.direction.trans direction
    text := moved step1 own1 (moved change writes b.verify)
    room := ⟨b.room.vector _ (by decide), by rw [bottom]; exact b.room.load _ _ (by decide),
      by rw [bottom]; exact b.room.store _ _ (by decide)⟩
    globals := passed.tls ▸ globals2.nested deepFit
    link := by rw [shift2, linked]; decide
    keyArg := a7.trans keyArg
    msgArg := a6.trans hashArg
    sigArg := a2.trans sigArg
    lenArg := a1.trans (lenArg.trans (by rw [size]; rfl))
    keyArea := b.keyArea.nested deepFit
    msgArea := b.hashArea.nested deepFit
    sigArea := b.sigArea.nested deepFit }
  refine .code path ((XOnly.verifySchnorr cover rep request).bind fun w reply => ?_)
  have sigSame : argument u.mem data 64#64 = sig := by
    refine (same (n := 64#64) b.sigArea b.idleSig).trans ?_
    have := r.sigBytes
    rwa [size] at this
  have verdict := reply.result
  rw [(same (n := 32#64) b.keyArea b.idleKey).trans r.keyBytes,
    (same (n := 32#64) b.hashArea b.idleHash).trans r.hashBytes, sigSame] at verdict
  have lowMem : Changes [(sp + deep.1, 49264)] u.mem w.mem := by
    have := reply.mem
    rwa [BitVec.add_assoc] at this
  have delta : Changes (spots sp [under]) v.mem w.mem := by
    refine (step1.parts fun q mem => ?_).trans (lowMem.parts fun q mem => ?_)
    · obtain rfl : q = (sp + 18446744073709551584#64, 24) := by simpa [spots] using mem
      exact ⟨(sp + under.1, under.2), by simp [spots], .offsets (by decide)⟩
    · rw [List.mem_singleton.mp mem]
      exact ⟨(sp + under.1, under.2), by simp [spots], .head (by decide)⟩
  have site : CallSite sp s.fsBase g (here + 180#64) w := by
    have back := reply.site
    rw [top2, linked, BitVec.sub_add_cancel, passed.tls] at back
    exact ⟨back.pc, back.top, fun j mem =>
      (back.kept j mem).trans ((passed.kept j mem).trans (call.kept j mem)), back.tls,
      back.direction⟩
  exact next w site verdict delta

/-- From its entry to its return, the function gives the verdict of the cache
or of BIP340. -/
theorem verifySchnorr (sha : lib.Covers (CoreSha.library p))
    (lookup : lib.Covers (CacheGet.library p seat cache.known))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp s seat cache this data pub hash digest key sig)
    (held : Held p (block 104) sp (s.fsBase + 40#64) this seat cache s.mem)
    (b : Below p sp s.fsBase s.mem seat.idle this data pub hash) (size : sig.length = 64) :
    Served p lib (Answer sp s seat.idle
      (cache.known (cache.schnorrEntry digest key sig) || Schnorr.verify key digest sig)) s := by
  have wide : ∀ q ∈ spots sp [owned 104] ++ seat.idle,
      ∃ w ∈ spots sp [deep] ++ seat.idle, Part q w := fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : q = (sp + (owned 104).1, (owned 104).2) := by simpa [spots] using mem
      exact ⟨(sp + deep.1, deep.2), by simp [spots], deep_part (by decide)⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  refine probe sha lookup r held (fun found v site bit mem => .done ⟨site, ?_, mem.parts wide⟩)
    fun found v miss => ?_
  · simpa [found] using bit
  rw [found, Bool.false_or]
  obtain ⟨heap, call⟩ := miss.call
  refine r.based cover rep b size call miss.direction miss.sigArg miss.lenArg miss.keyArg
    miss.hashArg miss.mem fun w site verdict delta => ?_
  obtain ⟨x, more, back, mem, bit⟩ := miss.back r site verdict (fun _ => held.store)
    (q := (sp + under.1, under.2)) (by simpa [spots] using delta)
    (b.room.store under.1 under.2 (by decide)) under_frame
    (under_away b.globals.guard.2) (under_away b.object.2)
  refine .code more (.done ⟨back, bit, mem ▸ ?_⟩)
  refine (miss.mem.parts wide).trans (delta.parts fun q mem => ?_)
  rw [List.mem_singleton.mp mem]
  exact ⟨(sp + deep.1, deep.2), by simp [spots], .head (by decide)⟩

end BtcLean.Impl.ISA.X86.CacheVerifySchnorr
