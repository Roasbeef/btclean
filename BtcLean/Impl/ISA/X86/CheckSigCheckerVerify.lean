import BtcLean.Impl.ISA.Spend.CheckEcdsa
import BtcLean.Impl.ISA.X86.CacheBase
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaMain
import BtcLean.Impl.ISA.X86.CheckSigCheckerIndirect
import BtcLean.Impl.ISA.X86.CheckSigCheckerVerdict
import BtcLean.Impl.ISA.X86.CheckSigVerifierClass
import BtcLean.Impl.ISA.X86.CheckSigVerify
import BtcLean.Impl.ISA.X86.CheckSigVerifyBytes
import BtcLean.Script.Spend.CheckContext

/-!
  # The x86-64 ECDSA checker verifies a signature

  The generic class calls CPubKey::Verify directly. The caching class first
  looks for the signature in its cache. It calls the function of the generic
  class if the cache does not have the signature.

  Checked claims:
  * Both classes return to the same place with the verdict in AL.
  * They change only the stack below the frame of the checker, and bytes that
    no caller relies on.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext SignatureCache)
open BtcLean.Secp256k1
open Core (CacheSeat)
open Core.SecpParse (Faithful)
open CoreTaproot (Caller Caller.apart codeLater)
open Hasher (user)
open StackBlock (Foreign spots)

set_option maxRecDepth 65536

/-- The stack below the frame of the checker. -/
abbrev belowCheck (sp : Word) : Word × Nat := (sp - 61440#64, 61440)

/-- The setting of a verification. -/
structure VerifySetting (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (fs sp : Word) (encode : Point → Vector UInt8 64)
    (sig : Nat → Nat → Vector UInt8 64) (key body : List UInt8) : Prop where
  /-- The program. -/
  ses : Session p H lib S base fs
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The object layouts determine their values. -/
  faithful : Faithful encode sig
  /-- The frame of the checker. -/
  frame : StackFrame S 61440 224 sp
  /-- The first byte of the key fits its length. -/
  shape : Spend.HasKeyShape key
  /-- The signature is short. -/
  bound : body.length < 520

/-- How the checker goes on. -/
def Judging (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (fs sp : Word) (u : State) (ok : Bool) : Prop :=
  ∀ v, CallSite sp fs u.regs (checkRule + 432) v →
    (v.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0) →
    H.Quiet [belowCheck sp] u.mem v.mem → Served p lib post v

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp checker table tx index prepared a : Word}
  {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop}
  {key digest body : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The stack below the frame belongs to the shared stack. -/
private theorem below_inside (frame : StackFrame S 61440 224 sp) : Part (belowCheck sp) S :=
  .trans (.head (by decide)) frame.inside

/-- An offset below the frame. -/
private theorem below_part (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440) :
    Part (sp + o, n) (belowCheck sp) := by
  have := Part.at_ (s := belowCheck sp) (o + 61440#64) n fit
  rwa [show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- The frame lies above it. -/
private theorem below_apart (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
    (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Apart (belowCheck sp) (sp + o, n) := by
  have := Apart.behind (a := sp - 61440#64) (n := n) (k := 61440) (o + 61440#64) one two
  rw [show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  exact this.symm

/-- The copy of the signature is not on the stack. -/
private theorem Digested.away (d : Digested H S base k fs sp checker a mine key digest body u) :
    Apart S (a, body.length) :=
  (d.work.away _ List.mem_cons_self).symm.mono_right (.head (Nat.le_succ _))

/-- The operands survive a call. -/
private theorem Digested.keeps (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (keep : H.Quiet [belowCheck sp] u.mem m) : VerifyBytes sp a key digest body m := by
  have small := keyShort z.shape
  have own (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      H.Owned u.mem (sp + o) n := d.work.owned (r := (sp + o, n)) ⟨S, by simp, z.frame.slot o n fit⟩
  have gap (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Clear [belowCheck sp] (sp + o) n :=
    .single (below_apart o n one two).reads
  have field (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      readLE m (sp + o) n = readLE u.mem (sp + o) n :=
    keep.keeps.read (own o n fit) (gap o n one (by omega))
  have value : (word body.length).toNat = body.length :=
    Counts.value (by have := z.bound; omega)
  have keyValue : (word key.length).toNat = key.length := Counts.value (by omega)
  refine ⟨(keep.keeps.argument ?_ ?_).trans d.keyBytes,
    (keep.keeps.argument (own _ _ (by decide)) (gap _ _ (by decide) (by decide))).trans d.dig,
    d.vec.some, (field _ _ (by decide) (by decide)).trans d.vec.first,
    (field _ _ (by decide) (by decide)).trans d.vec.last,
    (field _ _ (by decide) (by decide)).trans d.vec.stop,
    (keep.keeps.argument ?_ ?_).trans d.vec.body⟩
  · rw [keyValue]
    exact fun i lt => own 80#64 65 (by decide) i (by omega)
  · rw [keyValue]
    exact fun r mem i lt => gap 80#64 65 (by decide) (by decide) r mem i (by omega)
  · rw [value]
    exact d.work.owned (r := (a, body.length))
      ⟨(a, body.length + 1), by simp, .head (Nat.le_succ _)⟩
  · rw [value]
    exact .single (d.away.mono (below_inside z.frame)).reads

/-- The copy of the signature can be read. -/
private theorem Digested.read (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body) :
    UserSpan p.readable a body.length :=
  z.ses.readable d.work (r := (a, body.length))
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .head (Nat.le_succ _)⟩
    (by have := z.bound; dsimp only; omega)

/-- One call of CPubKey::Verify with its frame at the offset `e`. -/
private theorem Digested.job {back e : Word}
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (bytes : VerifyBytes sp a key digest body m) (inner : StackFrame S 57344 176 (sp + e))
    (part : Part (verifyRange (sp + e)) (belowCheck sp)) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + e + 168#64) 8 = back) :
    VerifyJob p H lib S base m fs (sp + e) back (sp + 80#64) (sp + 48#64) (sp + 16#64) a encode sig
      key digest body := by
  have small := keyShort z.shape
  exact {
    ses := z.ses
    held := z.held
    cover := z.cover
    faithful := z.faithful
    shape := z.shape
    frame := inner
    user
    link
    keyStack := (Part.head small).trans (z.frame.slot 80#64 65 (by decide))
    keyAway := ((below_apart 80#64 65 (by decide) (by decide)).mono part).mono_right (.head small)
    keyBytes := bytes.key
    digStack := z.frame.slot _ _ (by decide)
    digAway := (below_apart _ _ (by decide) (by decide)).mono part
    dig := bytes.digest
    vecStack := z.frame.slot _ _ (by decide)
    vecAway := (below_apart _ _ (by decide) (by decide)).mono part
    first := bytes.vec.first
    last := by rw [BitVec.add_assoc]; exact bytes.vec.last
    bound := by have := z.bound; omega
    read := d.read z
    away := d.away
    bytes := bytes.vec.body }

/-- The link of a direct call lies below the frame. -/
private theorem link_part : ∀ r ∈ spots sp [(18446744073709551608#64, 8)],
    Part r (belowCheck sp) := fun r mem => by
  obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
  exact below_part _ _ (by decide)

/-- The generic class verifies the signature. -/
private theorem Digested.generic
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (method : readLE u.mem checker 8 = table) (read : UserSpan p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreAMD64VerifyECDSASignatureBase)
    (read2 : UserSpan p.readable (table + 48#64) 8)
    (next : Judging p H lib post fs sp u (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  have start : u = ⟨checkRule + 393, u.regs, u.flags, u.mem, fs⟩ := by
    have pc := d.pc
    have tls := d.tls
    obtain ⟨pc', regs, flags, mem, seg⟩ := u
    obtain rfl : pc' = checkRule + 393 := pc
    obtain rfl : seg = fs := tls
    rfl
  obtain ⟨-, v, path, call, b7, b6, b2⟩ := askVerify (f := u.flags) (fs := fs) (z.ses.code d.work)
    (z.frame.room z.ses (by decide)) d.top d.this d.digestAt d.vecAt d.keyAt method read entry read2
  rw [← start] at path
  have low8 : sp - 8 = sp + 18446744073709551608#64 := linkSlot_eq sp
  have link : Changes (spots sp [(18446744073709551608#64, 8)]) u.mem v.mem :=
    call.changes .refl ⟨_, List.mem_cons_self, by decide⟩
  have ownBelow : ∀ r ∈ [belowCheck sp], H.Owned u.mem r.1 r.2 := fun r mem =>
    List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, below_inside z.frame⟩
  have step : Changes [belowCheck sp] u.mem v.mem := link.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, link_part r mem⟩
  have quiet := Heap.Quiet.changes step ownBelow
  have work := d.work.quiet quiet fun r mem => List.mem_singleton.mp mem ▸ below_inside z.frame
  have back : sp = sp + 18446744073709551440#64 + 176#64 := by
    rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
  have top : sp - 8 = sp + 18446744073709551440#64 + 168#64 := by
    rw [low8, BitVec.add_assoc]; rfl
  have inner : StackFrame S 57344 176 (sp + 18446744073709551440#64) :=
    z.frame.callee back (by decide) (by decide) (by decide)
  have part : Part (verifyRange (sp + 18446744073709551440#64)) (belowCheck sp) := by
    have := below_part (sp := sp) 18446744073709494096#64 57520 (by decide)
    rwa [verifyRange, show sp + 18446744073709551440#64 - BitVec.ofNat 64 57344 =
      sp + 18446744073709494096#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)]
  refine .code path ((d.job (back := checkRule + 432) z (d.keeps z quiet) inner part (by decide)
    (by rw [← top, ← call.top]; exact call.link)).served (q := u.regs) work call.pc
    (call.top.trans top) call.tls (path.direction.trans d.direction) call.kept b7 b6 b2
    fun w site bit change => ?_)
  rw [← back] at site
  exact next w site bit (Heap.Quiet.changes (step.trans (change.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ part⟩)) ownBelow)

/-- The stack pointer of the caching verifier. -/
private abbrev cacheSp (sp : Word) : Word := sp + 18446744073709551520#64

/-- The call of the caching verifier meets its conditions. -/
private theorem Digested.request {seat : CacheSeat} {cache : SignatureCache} {t : State}
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (held : CacheHeld p H lib S base checker seat cache)
    (work : HeapWork H S base t.mem ((a, body.length + 1) :: mine) k)
    (bytes : VerifyBytes sp a key digest body t.mem)
    (call : Calling sp fs u.regs u.mem coreAMD64CachingVerifyECDSASignatureBase (checkRule + 600) t)
    (df : t.directionFlag = false) (a7 : t.regs 7 = checker) (a6 : t.regs 6 = sp + 16#64)
    (a2 : t.regs 2 = sp + 80#64) (a1 : t.regs 1 = sp + 48#64) :
    CacheVerifyEcdsa.Request p (cacheSp sp) t seat cache checker (sp + 16#64) a (sp + 80#64)
      (sp + 48#64) digest key body := by
  have ses := z.ses
  have small := keyShort z.shape
  have part : Part (cacheSp sp + (CacheVerify.block 88).1, (CacheVerify.block 88).2)
      (belowCheck sp) := by
    rw [BitVec.add_assoc]
    exact below_part _ _ (by decide)
  have inS := part.trans (below_inside z.frame)
  have area {o : Word} {n : Nat} (fit : (o + 61440#64).toNat + n ≤ 61440 + 224)
      (one : 61440 ≤ (o + 61440#64).toNat) :
      Foreign (user p) (CacheVerify.block 88) (cacheSp sp) (sp + o) n :=
    ⟨span_part ses.read (z.frame.slot o n fit) (by dsimp only; omega),
      ((below_apart o n one (by omega)).mono part).reads⟩
  have code (c : CacheCode) := codeLater ses.write work (held.linked c)
  have top : sp - 8 = cacheSp sp + 88#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]; rfl
  have tls := call.tls
  exact {
    pc := call.pc
    top := call.top.trans top
    direction := df
    texts := ⟨code .ecdsa, code .ecdsaEntry, fun c => code (.service c), code .get⟩
    room := by
      have at_ : cacheSp sp - BitVec.ofNat 64 4264 = cacheSp sp + (CacheVerify.block 88).1 := by
        rw [BitVec.sub_eq_add_neg]
        exact congrArg (cacheSp sp + ·) (by decide)
      refine ⟨?_, ?_, ?_⟩
      · have := z.frame.aligned
        rw [BitVec.toNat_add]
        have even : (18446744073709551520#64).toNat % 16 = 0 := by decide
        omega
      · rw [at_]
        exact span_part (r := (cacheSp sp + (CacheVerify.block 88).1, 4264 + 88 + 8)) ses.read inS
          (by norm_num)
      · rw [at_]
        exact span_part (r := (cacheSp sp + (CacheVerify.block 88).1, 4264 + 88)) ses.write
          ((Part.head (by decide)).trans inS) (by norm_num)
    link := by rw [← top, ← call.top, call.link]; decide
    thisArg := a7
    vecArg := a6
    keyArg := a2
    hashArg := a1
    guard := by rw [tls]; exact ⟨ses.tls, (ses.away.mono inS).reads⟩
    held := by rw [tls]; exact held.point work inS ses.guard
    hashArea := area (by decide) (by decide)
    hashBytes := bytes.digest
    vecArea := area (by decide) (by decide)
    first := bytes.vec.first
    last := by rw [BitVec.add_assoc]; exact bytes.vec.last
    short := by have := z.bound; omega
    sigArea := ⟨d.read z, (d.away.mono inS).reads⟩
    sigBytes := bytes.vec.body
    valid := Spend.hasKeyLength_iff.mpr z.shape
    keyArea := (area (o := 80#64) (n := 65) (by decide) (by decide)).head _ small
    keyBytes := bytes.key }

/-- The caching class accepts a signature that its cache has and verifies
every other signature. -/
private theorem Digested.caching {seat : CacheSeat} {cache : SignatureCache}
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (held : CacheHeld p H lib S base checker seat cache)
    (method : readLE u.mem checker 8 = table) (read : UserSpan p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreAMD64CachingVerifyECDSASignatureBase)
    (read2 : UserSpan p.readable (table + 48#64) 8)
    (next : Judging p H lib post fs sp u (cache.known (cache.ecdsaEntry digest key body) ||
      Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  have start : u = ⟨checkRule + 393, u.regs, u.flags, u.mem, fs⟩ := by
    have pc := d.pc
    have tls := d.tls
    obtain ⟨pc', regs, flags, mem, seg⟩ := u
    obtain rfl : pc' = checkRule + 393 := pc
    obtain rfl : seg = fs := tls
    rfl
  have ses := z.ses
  obtain ⟨-, t, path, call, a7, a6, a2, a1⟩ := askCached (f := u.flags) (fs := fs)
    (ses.code d.work) (z.frame.room ses (by decide)) d.top d.bp d.this d.digestAt d.vecAt d.keyAt
    method read entry read2
  rw [← start] at path
  have ownBelow : ∀ r ∈ [belowCheck sp], H.Owned u.mem r.1 r.2 := fun r mem =>
    List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, below_inside z.frame⟩
  have quiet {rs : List (Word × Nat)} {m : Memory} (keep : Changes (rs ++ seat.idle) u.mem m)
      (low : ∀ r ∈ rs, Part r (belowCheck sp)) : H.Quiet [belowCheck sp] u.mem m := by
    refine held.hidden.quiet (keep.parts fun q mem => ?_) ownBelow
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), low q mem⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have workLater {m : Memory} (keep : H.Quiet [belowCheck sp] u.mem m) :=
    d.work.quiet keep fun r mem => List.mem_singleton.mp mem ▸ below_inside z.frame
  have link : Changes (spots sp [(18446744073709551608#64, 8)]) u.mem t.mem :=
    call.changes .refl ⟨_, List.mem_cons_self, by decide⟩
  have quiet0 := quiet (link.mono fun q mem => List.mem_append_left _ mem) link_part
  have r := d.request z held (workLater quiet0) (d.keeps z quiet0) call
    (path.direction.trans d.direction) a7 a6 a2 a1
  -- All later changes start at the call.
  let first : List (Word × Nat) :=
    spots sp [(18446744073709551608#64, 8)] ++ spots (cacheSp sp) [CacheVerify.owned 88]
  have firstLow : ∀ r ∈ first, Part r (belowCheck sp) := by
    intro r mem
    rcases List.mem_append.mp mem with mem | mem
    · exact link_part r mem
    · obtain rfl : r = (cacheSp sp + (CacheVerify.owned 88).1, (CacheVerify.owned 88).2) := by
        simpa [spots] using mem
      rw [BitVec.add_assoc]
      exact below_part _ _ (by decide)
  have since {m : Memory}
      (keep : Changes (spots (cacheSp sp) [CacheVerify.owned 88] ++ seat.idle) t.mem m) :
      Changes (first ++ seat.idle) u.mem m := by
    refine (link.mono fun q mem => ?_).trans (keep.mono fun q mem => ?_)
    · exact List.mem_append_left _ (List.mem_append_left _ mem)
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (List.mem_append_right _ mem)
      · exact List.mem_append_right _ mem
  have top : sp - 8 = cacheSp sp + 88#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]; rfl
  have linked : readLE t.mem (cacheSp sp + 88#64) 8 = checkRule + 600 := by
    rw [← top, ← call.top, call.link]
  -- The checker goes on behind the direct call.
  have joined {ok : Bool} {w : State} (go : Judging p H lib post fs sp u ok)
      (site : CallSite (cacheSp sp + 96#64) t.fsBase t.regs
        (readLE t.mem (cacheSp sp + 88#64) 8) w)
      (bit : (w.regs 0).truncate 8 = if ok then (1 : BitVec 8) else 0)
      (keep : H.Quiet [belowCheck sp] u.mem w.mem) : Served p lib post w := by
    have code := ses.code (workLater keep)
    rw [linked, call.tls] at site
    obtain ⟨pc, regs, flags, mem, seg⟩ := w
    obtain ⟨at_, high, kept, tls, df⟩ := site
    dsimp only at *
    subst at_ tls
    obtain ⟨-, x, more, rfl⟩ := cachedJoined (r := regs) (f := flags) (fs := seg) code
    refine .code more (go _ ⟨rfl, ?_, fun j own => (kept j own).trans (call.kept j own), rfl, df⟩
      bit keep)
    change regs 4 = sp
    rw [high, BitVec.add_assoc]
    exact BitVec.add_zero sp
  refine .code path (CacheVerifyEcdsa.probe held.sha held.lookup r
    (fun found v site bit mem => ?_) fun found v miss => ?_)
  · rw [found, Bool.true_or] at next
    exact joined next site bit (quiet (since mem) firstLow)
  rw [found, Bool.false_or] at next
  -- The function of the generic class jumps to the method of the key.
  let low : Word × Nat := verifyRange (sp + 18446744073709551344#64)
  have lowEq : low = (sp + 18446744073709494000#64, 57520) := by
    refine Prod.ext ?_ rfl
    change sp + 18446744073709551344#64 - 57344#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have lowPart : Part low (belowCheck sp) := lowEq ▸ below_part _ _ (by decide)
  have lowS := lowPart.trans (below_inside z.frame)
  have lowOwn : UserSpan p.writable low.1 low.2 :=
    span_part ses.write lowS (by rw [lowEq]; norm_num)
  have work1 := workLater (quiet (since miss.mem) firstLow)
  have code1 (c : CacheCode) := codeLater ses.write work1 (held.linked c)
  obtain ⟨heap, inside⟩ := miss.call
  have at0 : sp + 18446744073709551488#64 - BitVec.ofNat 64 0 = sp + 18446744073709551488#64 :=
    BitVec.sub_zero _
  have inBase : Part (sp + 18446744073709551488#64, 32) S :=
    (below_part _ _ (by decide)).trans (below_inside z.frame)
  have room : StackRoom p 0 24 8 (sp + 18446744073709551488#64) := by
    refine ⟨?_, by
      rw [at0]
      exact span_part (r := (sp + 18446744073709551488#64, 32)) ses.read inBase (by norm_num), ?_⟩
    · have := z.frame.aligned
      rw [BitVec.toNat_add]
      have even : (18446744073709551488#64).toNat % 16 = 0 := by decide
      omega
    · rw [at0]
      exact span_part (r := (sp + 18446744073709551488#64, 24)) ses.write
        ((Part.head (by decide)).trans inBase) (by norm_num)
  have start1 : v = ⟨coreAMD64VerifyECDSASignatureBase, v.regs, v.flags, v.mem, t.fsBase⟩ := by
    have pc := inside.pc
    have tls := inside.tls
    obtain ⟨pc', regs, flags, mem, seg⟩ := v
    obtain rfl : pc' = coreAMD64VerifyECDSASignatureBase := pc
    obtain rfl : seg = t.fsBase := tls
    rfl
  have low1 : cacheSp sp - 8 = sp + 18446744073709551512#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]; rfl
  obtain ⟨-, u2, path2, passed, b7, b6, b2⟩ := CacheBase.ecdsaPassed (r := v.regs) (f := v.flags)
    (fs := t.fsBase) (code1 .ecdsaBase) room
    (by rw [inside.top, low1, BitVec.add_assoc]; rfl) (call.tls ▸ ses.tls)
    (by rw [at0, call.tls]; exact (ses.away.mono inBase).reads)
  rw [← start1] at path2
  have base2 : Changes [low] v.mem u2.mem := by
    refine passed.mem.parts fun q mem => ⟨_, List.mem_singleton_self _, ?_⟩
    obtain rfl : q = (sp + 18446744073709551488#64 + 0#64, 24) := by simpa [spots] using mem
    rw [lowEq, BitVec.add_zero]
    have := Part.at_ (s := (sp + 18446744073709494000#64, 57520)) 57488#64 24
      (by decide : (57488#64).toNat + 24 ≤ 57520)
    rwa [BitVec.add_assoc] at this
  have total {m : Memory} (more : Changes [low] v.mem m) : H.Quiet [belowCheck sp] u.mem m := by
    refine quiet (rs := first ++ [low])
      (((since miss.mem).mono fun q mem => ?_).trans (more.mono fun q mem => ?_)) fun q mem => ?_
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (List.mem_append_left _ mem)
      · exact List.mem_append_right _ mem
    · exact List.mem_append_left _ (List.mem_append_right _ mem)
    · rcases List.mem_append.mp mem with mem | mem
      · exact firstLow q mem
      · exact List.mem_singleton.mp mem ▸ lowPart
  have inner : StackFrame S 57344 176 (sp + 18446744073709551344#64) := by
    have middle : StackFrame S 57520 96 (cacheSp sp) :=
      z.frame.callee (by rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) (by decide)
        (by decide) (by decide)
    exact middle.callee (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide) (by decide)
  have top2 : u2.regs 4 = sp + 18446744073709551512#64 := by
    rw [passed.top, BitVec.add_assoc]; rfl
  have link2 : readLE u2.mem (sp + 18446744073709551512#64) 8 =
      CacheVerifyEcdsa.here + 161#64 := by
    have : readLE u2.mem (sp + 18446744073709551512#64) 8 =
        readLE v.mem (sp + 18446744073709551512#64) 8 := by
      refine passed.mem.read ?_
      have := StackBlock.clearSpot (os := [(0#64, 24)]) (sp + 18446744073709551488#64) 24#64 8
        (by decide)
      rwa [BitVec.add_assoc] at this
    rw [this, ← low1, ← inside.top, inside.link]
  refine .code path2 ((d.job (back := CacheVerifyEcdsa.here + 161#64) z (d.keeps z (total base2))
    inner lowPart (by decide) (by rw [BitVec.add_assoc]; exact link2)).served (q := v.regs)
    (workLater (total base2)) passed.pc (by rw [top2, BitVec.add_assoc]; rfl)
    (passed.tls.trans call.tls)
    (path2.direction.trans miss.direction) passed.kept (b7.trans miss.keyArg)
    (b6.trans miss.hashArg) (b2.trans miss.vecArg) fun w site bit change => ?_)
  have site' : CallSite (cacheSp sp) t.fsBase (CacheVerifyEcdsa.live t.regs (cacheSp sp))
      (CacheVerifyEcdsa.here + 161#64) w :=
    ⟨site.pc, by rw [site.top, BitVec.add_assoc]; rfl, fun j mem =>
      (site.kept j mem).trans (inside.kept j mem), site.tls.trans call.tls.symm, site.direction⟩
  have delta : Changes [low] v.mem w.mem := base2.trans change
  obtain ⟨x, more, last, mem, bit'⟩ := miss.back r site' bit delta lowOwn
    (by
      rw [lowEq]
      have := Apart.behind (a := sp + 18446744073709494000#64) (n := 96) (k := 57520) 57520#64
        (by decide) (by decide)
      rw [BitVec.add_assoc] at this
      exact this.symm)
    (call.tls ▸ ses.away.mono lowS) ((Caller.apart held.object).mono lowS)
  exact .code more (joined next last bit' (mem ▸ total delta))

/-- The checker verifies the signature as its class does. -/
theorem verifyCall {ctx : CheckContext}
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (object : CheckerObject p H S base checker table tx index prepared)
    (kind : EcdsaClass p H lib S base checker table ctx.cache) :
    VerifyCall p H lib post S base k fs sp checker mine key digest body
      (ctx.knowsEcdsa digest key body || Ecdsa.verifyEncoded false key body digest) := by
  intro u a d next
  have method : readLE u.mem checker 8 = table := by
    have := object.field d.work 0 8 (by decide)
    rw [show checker + BitVec.ofNat 64 0 = checker from BitVec.add_zero checker] at this
    exact this.trans object.method
  have read : UserSpan p.readable checker 8 := by
    simpa using object.read.field 0 8 (by norm_num)
  have entry := d.work.read object.entryOwn object.entryAway.reads
  obtain ⟨idle, kind⟩ := kind
  cases kind with
  | generic none quiet own =>
    rw [CheckContext.knowsEcdsa_plain none, Bool.false_or] at next
    exact d.generic z method read (entry.trans own) object.entryRead next
  | caching cache seat some quiet own held =>
    simp only [CheckContext.knowsEcdsa, some] at next
    exact d.caching z held method read (entry.trans own) object.entryRead next

end BtcLean.Impl.ISA.X86.CheckSig
