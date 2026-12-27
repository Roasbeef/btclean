import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrBelow
import BtcLean.Impl.ISA.RV64.CacheVerifySchnorrMain

/-!
  # The Schnorr verifier of Core's caching checker on RV64

  CachingTransactionSignatureChecker::VerifySchnorrSignature accepts a
  signature that the cache has and verifies every other signature.

  Checked claims:
  * After a miss the base class gives the BIP340 verdict.
  * The function returns true exactly when the cache has the entry of the
    signature or the BIP340 verdict is true.
  * It changes only its stack and the marks of the cache.
-/

namespace BtcLean.Impl.ISA.RV64.CacheVerifySchnorr

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1 (Schnorr.verify)
open Core (CacheSeat)
open Core.SecpParse (Faithful)
open CacheVerify (block Held)
open CoreSpend (Calling CallSite)
open Hasher (Env)
open ShaReply (argument)
open StackBlock (Foreign Nested Within spots)

set_option maxRecDepth 65536

/-- The return of the function with the verdict `ok`. -/
structure Answer (sp : Word) (s : State) (idle : List (Word × Nat)) (ok : Bool) (u : State) :
    Prop where
  /-- The caller goes on with its registers. -/
  site : CallSite (sp + 112#64) s.regs (s.regs 1) u
  /-- A0 is the verdict. -/
  result : u.regs 10 = if ok then 1 else 0
  /-- Only the stack block and the marks of the cache change. -/
  mem : Changes (spots sp [deep] ++ idle) s.mem u.mem

variable {p : Permissions} {lib : Library} {sp cell this data pub hash : Word} {m : Memory}
  {s : State} {seat : CacheSeat} {cache : SignatureCache} {digest key sig : List UInt8}
  {v : State} {g : Nat → Word} {post : State → Prop}
  {encode : Secp256k1.Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- Listed offsets lie in the block. -/
private theorem deep_part {o : Word} {n : Nat} (fit : Within deep [(o, n)]) :
    Part (sp + o, n) (sp + deep.1, deep.2) := by
  have := Part.at_ (s := (sp + deep.1, deep.2)) (o - deep.1) n (fit (o, n) (by simp))
  rwa [BitVec.add_assoc, BitVec.add_comm deep.1, BitVec.sub_add_cancel] at this

/-- A range of the block can be accessed. -/
private theorem deep_span {ok : Word → Prop} (h : Span ok (sp + deep.1) deep.2) (o : Word)
    (n : Nat) (fit : (o - deep.1).toNat + n ≤ deep.2) : Span ok (sp + o) n := by
  have := h.field (o - deep.1).toNat n fit
  rwa [StackBlock.rebase deep] at this

/-- A frame at an offset divisible by 16 is aligned. -/
private theorem even {d : Word} (h : sp.toNat % 16 = 0) (fit : d.toNat % 16 = 0) :
    (sp + d).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]
  omega

/-- The part of the block below the frame. -/
abbrev under : Word × Nat := (deep.1, 49296)

/-- It has no common byte with the frame. -/
theorem under_frame : Apart (sp + under.1, under.2) (sp, 112) := by
  have := Apart.behind (a := sp + deep.1) (n := 112) (k := 49296) 49296#64 (by decide) (by decide)
  rw [BitVec.add_assoc] at this
  simpa using this.symm

/-- A caller range misses it. -/
theorem under_away {a : Word} {n : Nat} (away : StackBlock.Away deep sp a n) :
    Apart (sp + under.1, under.2) (a, n) :=
  (Apart.of_reads (r := (a, n)) away).mono (.head (by decide))

/-- After a miss, the base class returns to the function with the verdict of
BIP340. -/
theorem Request.based (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (b : Below p sp cell s.mem seat.idle this data pub hash) (size : sig.length = 64)
    (call : Calling sp g v.mem coreRV64VerifySchnorrSignatureBase (here + 134#64) v)
    (sigArg : v.regs 11 = data) (lenArg : v.regs 12 = word sig.length)
    (keyArg : v.regs 13 = pub) (hashArg : v.regs 14 = hash)
    (change : Changes (spots sp [block] ++ seat.idle) s.mem v.mem)
    (next : ∀ w, CallSite sp g (here + 134#64) w →
      w.regs 10 = (if Schnorr.verify key digest sig then 1 else 0) →
        Changes (spots sp [under]) v.mem w.mem → Served p lib post w) :
    Served p lib post v := by
  have writes : ∀ q ∈ spots sp [block] ++ seat.idle, Span p.writable q.1 q.2 := fun q mem =>
    (List.mem_append.mp mem).elim (r.stack.own (by decide) q) (r.held.idleOwn q)
  have inBlock : Within deep [block] := by decide
  have clear {a : Word} {n : Nat} (away : StackBlock.Away deep sp a n)
      (idle : Clear seat.idle a n) : Clear (spots sp [block] ++ seat.idle) a n := fun q mem =>
    (List.mem_append.mp mem).elim (away.clear inBlock q) (idle q)
  have env0 : Env CacheBase.schnorr p (sp + 18446744073709551568#64) v.mem := by
    have := b.texts CacheBase.schnorr (by simp)
    refine Env.after ⟨this, r.texts.services, even r.stack.aligned (by decide), ?_, ?_⟩ change
      writes
    · rw [BitVec.add_assoc]; exact deep_span b.read _ _ (by decide)
    · rw [BitVec.add_assoc]; exact deep_span b.write _ _ (by decide)
  obtain ⟨globals1, same1⟩ := b.globals.survive change writes
    ⟨clear b.globals.table b.idleContext.got, clear b.globals.slot b.idleContext.slot,
      clear b.globals.context b.idleContext.context⟩ (clear b.globals.got.2 b.idleGot)
    (clear b.globals.guard.2 r.held.idleGuard)
  have fit : Nested deep CacheBase.schnorr.zone 18446744073709551568#64 := by decide
  have start : v = ⟨coreRV64VerifySchnorrSignatureBase, v.regs, v.mem⟩ := by
    have pc := call.pc
    obtain ⟨pc', regs, mem⟩ := v
    obtain rfl : pc' = coreRV64VerifySchnorrSignatureBase := pc
    rfl
  obtain ⟨u, path, passed, a0, a1, a2, a3⟩ := CacheBase.schnorrPassed (r := v.regs) env0
    (by rw [call.top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm)
    (b.globals.got.nested fit) globals1.gotEntry (b.globals.guard.nested fit) b.globals.round
  rw [← start] at path
  have own1 : ∀ q ∈ spots (sp + 18446744073709551568#64) [(0#64, 48)],
      Span p.writable q.1 q.2 := fun q mem => by
    obtain rfl : q = (sp + 18446744073709551568#64 + 0#64, 48) := by simpa [spots] using mem
    rw [BitVec.add_assoc]
    exact deep_span b.write _ 48 (by decide)
  have step1 : Changes (spots sp [(18446744073709551568#64, 48)]) v.mem u.mem := by
    have := passed.mem
    simpa only [spots, List.map_cons, List.map_nil, BitVec.add_zero] using this
  have own1' := own1
  simp only [spots, List.map_cons, List.map_nil, BitVec.add_zero] at own1'
  have in1 : Within deep [(18446744073709551568#64, 48)] := by decide
  obtain ⟨globals2, -⟩ := globals1.after step1 own1' in1
  have deepFit : Nested deep XOnly.verifyZone 18446744073709551472#64 := by decide
  have same {a : Word} {n : Word} (area : Foreign p.readable deep sp a n.toNat)
      (idle : Clear seat.idle a n.toNat) : argument u.mem a n = argument s.mem a n :=
    (step1.argument (area.2.clear in1)).trans (change.argument (clear area.2 idle))
  have request : XOnly.VerifyRequest p (sp + 18446744073709551472#64) cell u pub hash data := {
    pc := passed.pc
    top := by rw [passed.top, BitVec.add_assoc, BitVec.add_assoc]; rfl
    env := by
      have := b.texts XOnly.verifyRoutine (by simp)
      refine Env.after (Env.after ⟨this, r.texts.services, even r.stack.aligned (by decide), ?_,
        ?_⟩ change writes) step1 own1'
      · rw [BitVec.add_assoc]; exact deep_span b.read _ _ (by decide)
      · rw [BitVec.add_assoc]; exact deep_span b.write _ _ (by decide)
    room := by
      refine ⟨even r.stack.aligned (by decide), ?_, ?_⟩
      · rw [BitVec.add_assoc]; exact deep_span b.read _ _ (by decide)
      · rw [BitVec.add_assoc]; exact deep_span b.write _ _ (by decide)
    globals := globals2.nested deepFit
    link := by rw [passed.link, call.link]; decide
    keyArg := a0.trans keyArg
    msgArg := a1.trans hashArg
    sigArg := a2.trans sigArg
    lenArg := a3.trans (lenArg.trans (by rw [size]; rfl))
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
  have lowMem : Changes [(sp + deep.1, 49296)] u.mem w.mem := by
    have := reply.mem
    rwa [BitVec.add_assoc] at this
  have delta : Changes [(sp + deep.1, 49296)] v.mem w.mem := by
    refine (step1.parts fun q mem => ?_).trans lowMem
    obtain rfl : q = (sp + 18446744073709551568#64, 48) := by simpa [spots] using mem
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have := Part.at_ (s := (sp + deep.1, 49296)) 49248#64 48
      (by decide : (49248#64).toNat + 48 ≤ 49296)
    rwa [BitVec.add_assoc] at this
  have site : CallSite sp g (here + 134#64) w := by
    refine ⟨reply.pc.trans (passed.link.trans call.link), ?_, fun j mem =>
      (reply.kept j mem).trans ((passed.kept j mem).trans (call.kept j mem))⟩
    rw [reply.top, passed.top, BitVec.add_assoc]
    exact BitVec.add_zero sp
  exact next w site verdict (by simpa [spots] using delta)

/-- From its entry to its return, the function gives the verdict of the cache
or of BIP340. -/
theorem verifySchnorr (sha : lib.Covers (CoreSha.library p))
    (lookup : lib.Covers (CacheGet.library p seat cache.known))
    (cover : lib.Covers (XOnly.library p encode)) (rep : Faithful encode pair)
    (r : Request p sp cell s seat cache this data pub hash digest key sig)
    (held : Held p block sp cell this seat cache s.mem)
    (b : Below p sp cell s.mem seat.idle this data pub hash) (size : sig.length = 64) :
    Served p lib (Answer sp s seat.idle
      (cache.known (cache.schnorrEntry digest key sig) || Schnorr.verify key digest sig)) s := by
  have wide : ∀ q ∈ spots sp [block] ++ seat.idle,
      ∃ w ∈ spots sp [deep] ++ seat.idle, Part q w := fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : q = (sp + block.1, block.2) := by simpa [spots] using mem
      exact ⟨(sp + deep.1, deep.2), by simp [spots], deep_part (by decide)⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  refine probe sha lookup r held (fun found v site bit mem => .done ⟨site, ?_, mem.parts wide⟩)
    fun found v miss => ?_
  · simpa [found] using bit
  rw [found, Bool.false_or]
  refine r.based cover rep b size miss.call miss.sigArg miss.lenArg miss.keyArg miss.hashArg
    miss.mem fun w site verdict delta => ?_
  obtain ⟨x, more, back, mem, bit⟩ := miss.back r site verdict (fun _ => held.store)
    (q := (sp + under.1, under.2)) (by simpa [spots] using delta)
    (deep_span b.write under.1 under.2 (by decide)) under_frame
    (under_away b.globals.guard.2) (under_away b.object.2)
  refine .code more (.done ⟨back, bit, mem ▸ ?_⟩)
  refine (miss.mem.parts wide).trans (delta.parts fun q mem => ?_)
  rw [List.mem_singleton.mp mem]
  exact ⟨(sp + deep.1, deep.2), by simp [spots], .head (by decide)⟩

end BtcLean.Impl.ISA.RV64.CacheVerifySchnorr
