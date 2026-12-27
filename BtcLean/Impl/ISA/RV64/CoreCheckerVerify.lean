import BtcLean.Impl.ISA.RV64.CacheBase
import BtcLean.Impl.ISA.RV64.CacheVerifyEcdsaMain
import BtcLean.Impl.ISA.RV64.CoreCheckerIndirect
import BtcLean.Impl.ISA.RV64.CoreCheckerObject
import BtcLean.Impl.ISA.RV64.CoreCheckerShort
import BtcLean.Impl.ISA.RV64.CoreVerifierClass
import BtcLean.Impl.ISA.RV64.CoreVerify
import BtcLean.Impl.ISA.RV64.CoreVerifyBytes
import BtcLean.Impl.ISA.Spend.CheckEcdsa

/-!
  # The RV64 ECDSA checker verifies a signature

  The generic class calls CPubKey::Verify directly. The caching class first
  looks for the signature in its cache. It calls the function of the generic
  class if the cache does not have the signature.

  Checked claims:
  * Both classes return to the same place with the verdict in A0.
  * They change only the stack below the frame of the checker, and bytes that
    no caller relies on.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (CheckContext SignatureCache)
open BtcLean.Secp256k1
open Core (CacheSeat)
open Core.SecpParse
open StackBlock (Foreign spots)

set_option maxRecDepth 65536

/-- The stack below the frame of the checker. -/
def belowCheck (sp : Word) : Word × Nat := (sp - 61440#64, 61440)

/-- The checker after the digest call. -/
structure Digested (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell sp checker a : Word) (mine : List (Word × Nat)) (k : Nat)
    (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (key digest body : List UInt8) (u : State) : Prop where
  /-- The program. -/
  ses : Session p H lib S base cell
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
  /-- The digest function has returned. -/
  pc : u.pc = checkRule + 316
  /-- The stack pointer. -/
  top : u.regs 2 = sp
  /-- S0 is the checker. -/
  this : u.regs 8 = checker
  /-- S1 is the vector. -/
  vecAt : u.regs 9 = sp + 8#64
  /-- S5 is the digest. -/
  digestAt : u.regs 21 = sp + 32#64
  /-- S6 is the key. -/
  keyAt : u.regs 22 = sp + 64#64
  /-- The storage in use. -/
  work : HeapWork H S base u.mem mine k
  /-- The operands. -/
  bytes : VerifyBytes sp a key digest body u.mem
  /-- The copy of the signature can be read. -/
  read : Span p.readable a body.length
  /-- It is a block in use. -/
  own : ∃ r ∈ mine, Part (a, body.length) r
  /-- The signature is short. -/
  short : body.length < 2 ^ 29

/-- How the checker goes on. -/
def Judging (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (sp : Word) (u : State) (ok : Bool) : Prop :=
  ∀ v, CallSite sp u.regs (checkRule + 342) v → v.regs 10 = (if ok then 1 else 0) →
    H.Quiet [belowCheck sp] u.mem v.mem → Served p lib post v

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp checker table tx index prepared a : Word}
  {mine : List (Word × Nat)} {k : Nat} {u : State} {post : State → Prop}
  {key digest body : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The stack below the frame belongs to the shared stack. -/
theorem belowCheck_inside (frame : StackFrame S 61440 224 sp) : Part (belowCheck sp) S :=
  .trans (.head (by decide)) frame.inside

/-- An offset below the frame. -/
private theorem below_part (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440) :
    Part (sp + o, n) (belowCheck sp) := by
  have := Part.at_ (s := belowCheck sp) (o + 61440#64) n fit
  rwa [belowCheck, show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- The frame lies above it. -/
private theorem below_apart (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
    (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Apart (belowCheck sp) (sp + o, n) := by
  have := Apart.behind (a := sp - 61440#64) (n := n) (k := 61440) (o + 61440#64) one two
  rw [show sp - 61440#64 + (o + 61440#64) = sp + o by
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  exact this.symm

/-- The copy of the signature is not on the stack. -/
theorem Digested.away
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u) :
    Apart S (a, body.length) := by
  obtain ⟨r, mem, part⟩ := d.own
  exact ((d.work.away r mem).mono_right .refl).symm.mono_right part

/-- The operands survive a call. -/
theorem Digested.keeps
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (keep : H.Quiet [belowCheck sp] u.mem m) : VerifyBytes sp a key digest body m := by
  have small := keyShort d.shape
  have own (o : Word) (n : Nat) (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      H.Owned u.mem (sp + o) n := d.work.owned (r := (sp + o, n)) ⟨S, by simp, d.frame.slot o n fit⟩
  have gap (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (two : (o + 61440#64).toNat + n ≤ 2 ^ 64) : Clear [belowCheck sp] (sp + o) n :=
    .single (below_apart o n one two).reads
  have field (o : Word) (n : Nat) (one : 61440 ≤ (o + 61440#64).toNat)
      (fit : (o + 61440#64).toNat + n ≤ 61440 + 224) :
      readLE m (sp + o) n = readLE u.mem (sp + o) n :=
    keep.keeps.read (own o n fit) (gap o n one (by omega))
  have value : (word body.length).toNat = body.length :=
    X86.Counts.value (by have := d.short; omega)
  have keyValue : (word key.length).toNat = key.length := X86.Counts.value (by omega)
  refine ⟨(keep.keeps.argument ?_ ?_).trans d.bytes.key,
    (keep.keeps.argument (own _ _ (by decide)) (gap _ _ (by decide) (by decide))).trans
      d.bytes.digest,
    d.bytes.vec.some, (field _ _ (by decide) (by decide)).trans d.bytes.vec.first,
    (field _ _ (by decide) (by decide)).trans d.bytes.vec.last,
    (field _ _ (by decide) (by decide)).trans d.bytes.vec.stop,
    (keep.keeps.argument ?_ ?_).trans d.bytes.vec.body⟩
  · rw [keyValue]
    exact fun i lt => own 64#64 65 (by decide) i (by omega)
  · rw [keyValue]
    exact fun r mem i lt => gap 64#64 65 (by decide) (by decide) r mem i (by omega)
  · rw [value]
    obtain ⟨r, mem, part⟩ := d.own
    exact d.work.owned (r := (a, body.length)) ⟨r, List.mem_cons_of_mem _ mem, part⟩
  · rw [value]
    exact .single (d.away.mono (belowCheck_inside d.frame)).reads

/-- One call of CPubKey::Verify with its frame at the offset `e`. -/
private theorem Digested.job {back e : Word}
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (bytes : VerifyBytes sp a key digest body m) (inner : StackFrame S 50176 192 (sp + e))
    (part : Part (verifyRange (sp + e)) (belowCheck sp)) (even : back.toNat % 2 = 0) :
    VerifyJob p H lib S base m cell (sp + e) back (sp + 64#64) (sp + 32#64) (sp + 8#64) a encode
      sig key digest body := by
  have small := keyShort d.shape
  exact {
    ses := d.ses
    held := d.held
    cover := d.cover
    faithful := d.faithful
    shape := d.shape
    frame := inner
    even
    keyStack := (Part.head small).trans (d.frame.slot 64#64 65 (by decide))
    keyAway := ((below_apart 64#64 65 (by decide) (by decide)).mono part).mono_right (.head small)
    keyBytes := bytes.key
    digStack := d.frame.slot _ _ (by decide)
    digAway := (below_apart _ _ (by decide) (by decide)).mono part
    dig := bytes.digest
    vecStack := d.frame.slot _ _ (by decide)
    vecEven := (d.frame.room d.ses).even 8#64 8 (by decide)
    vecAway := (below_apart _ _ (by decide) (by decide)).mono part
    first := bytes.vec.first
    last := by rw [BitVec.add_assoc]; exact bytes.vec.last
    bound := by have := d.short; omega
    read := d.read
    away := d.away
    bytes := bytes.vec.body }

/-- The generic class verifies the signature. -/
theorem Digested.generic
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (method : readLE u.mem checker 8 = table) (read : DataAccess p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreRV64VerifyECDSASignatureBase)
    (read2 : DataAccess p.readable (table + 48#64) 8)
    (next : Judging p H lib post sp u (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  have start : u = ⟨checkRule + 316, u.regs, u.mem⟩ := by
    have pc := d.pc
    obtain ⟨pc', regs, mem⟩ := u
    obtain rfl : pc' = checkRule + 316 := pc
    rfl
  obtain ⟨v, path, call, b0, b1, b2⟩ := checkerVerify (d.ses.code d.work) d.top d.this d.vecAt
    d.digestAt d.keyAt method read entry read2
  rw [← start] at path
  have back : sp = sp + 18446744073709551424#64 + 192#64 := by
    rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
  have inner : StackFrame S 50176 192 (sp + 18446744073709551424#64) :=
    d.frame.callee back (by decide) (by decide) (by decide)
  have part : Part (verifyRange (sp + 18446744073709551424#64)) (belowCheck sp) := by
    have := below_part (sp := sp) 18446744073709501248#64 (50176 + 192) (by decide)
    rwa [verifyRange, show sp + 18446744073709551424#64 - BitVec.ofNat 64 50176 =
      sp + 18446744073709501248#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (sp + ·) (by decide)]
  refine .code path ((d.job d.bytes inner part (by decide)).served (g := u.regs) d.work
    ⟨call.pc, call.mem, call.link, call.top.trans back, call.kept⟩ b0 b1 b2
    fun w site bit change => ?_)
  rw [← back] at site
  exact next w site bit (Heap.Quiet.changes (change.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ part⟩) fun r mem =>
      List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, belowCheck_inside d.frame⟩)

/-- The stack pointer of the caching verifier. -/
private abbrev cacheSp (sp : Word) : Word := sp + 18446744073709551504#64

/-- The call of the caching verifier meets its conditions. -/
private theorem Digested.request {seat : CacheSeat} {cache : SignatureCache} {t : State}
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (held : CacheHeld p H lib S base checker seat cache)
    (call : Calling sp u.regs u.mem coreRV64CachingVerifyECDSASignatureBase (checkRule + 396) t)
    (a0 : t.regs 10 = checker) (a1 : t.regs 11 = sp + 8#64) (a2 : t.regs 12 = sp + 64#64)
    (a3 : t.regs 13 = sp + 32#64) :
    CacheVerifyEcdsa.Request p (cacheSp sp) cell t seat cache checker (sp + 8#64) a (sp + 64#64)
      (sp + 32#64) digest key body := by
  have ses := d.ses
  have small := keyShort d.shape
  have part : Part (cacheSp sp + CacheVerify.block.1, CacheVerify.block.2) (belowCheck sp) := by
    rw [BitVec.add_assoc]
    exact below_part _ _ (by decide)
  have inS := part.trans (belowCheck_inside d.frame)
  have area {o : Word} {n : Nat} (fit : (o + 61440#64).toNat + n ≤ 61440 + 224)
      (one : 61440 ≤ (o + 61440#64).toNat) :
      Foreign p.readable CacheVerify.block (cacheSp sp) (sp + o) n :=
    ⟨(ses.stack (d.frame.slot o n fit)).1,
      ((below_apart o n one (by omega)).mono part).reads⟩
  have code (c : CacheCode) := CoreTaproot.codeLater ses.write d.work (held.linked c)
  exact {
    pc := call.pc
    top := by rw [call.top, BitVec.add_assoc]; exact (BitVec.add_zero sp).symm
    texts := by
      rw [call.mem]
      exact ⟨code .ecdsa, code .ecdsaEntry, fun c => code (.service c), code .get⟩
    stack := by
      refine ⟨?_, (ses.stack inS).1, (ses.stack inS).2⟩
      have := d.frame.aligned
      rw [BitVec.toNat_add]
      have even : (18446744073709551504#64).toNat % 16 = 0 := by decide
      omega
    link := by rw [call.link]; decide
    thisArg := a0
    vecArg := a1
    keyArg := a2
    hashArg := a3
    got := ⟨ses.slotRead.2, (ses.slotAway.mono inS).reads⟩
    gotEntry := by rw [call.mem]; exact ses.slot d.work
    guard := ⟨ses.tls.2, (ses.away.mono inS).reads⟩
    round := ses.tls.1
    held := by rw [call.mem]; exact held.point d.work inS ses.guard
    hashArea := area (by decide) (by decide)
    hashBytes := by rw [call.mem]; exact d.bytes.digest
    vecArea := area (by decide) (by decide)
    vecEven := (d.frame.room ses).even 8#64 8 (by decide)
    first := by rw [call.mem]; exact d.bytes.vec.first
    last := by rw [call.mem, BitVec.add_assoc]; exact d.bytes.vec.last
    short := by have := d.short; omega
    sigArea := ⟨d.read, (d.away.mono inS).reads⟩
    sigBytes := by rw [call.mem]; exact d.bytes.vec.body
    valid := Spend.hasKeyLength_iff.mpr d.shape
    keyArea := (area (o := 64#64) (n := 65) (by decide) (by decide)).head _ small
    keyBytes := by rw [call.mem]; exact d.bytes.key }

/-- The caching class accepts a signature that its cache has and verifies
every other signature. -/
theorem Digested.caching {seat : CacheSeat} {cache : SignatureCache}
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (held : CacheHeld p H lib S base checker seat cache)
    (method : readLE u.mem checker 8 = table) (read : DataAccess p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreRV64CachingVerifyECDSASignatureBase)
    (read2 : DataAccess p.readable (table + 48#64) 8)
    (next : Judging p H lib post sp u (cache.known (cache.ecdsaEntry digest key body) ||
      Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  have start : u = ⟨checkRule + 316, u.regs, u.mem⟩ := by
    have pc := d.pc
    obtain ⟨pc', regs, mem⟩ := u
    obtain rfl : pc' = checkRule + 316 := pc
    rfl
  obtain ⟨t, path, call, a0, a1, a2, a3⟩ := checkerCached (d.ses.code d.work) d.top d.this d.vecAt
    d.digestAt d.keyAt method read entry read2
  rw [← start] at path
  have r := d.request held call a0 a1 a2 a3
  have ses := d.ses
  have ownBelow : H.Owned u.mem (belowCheck sp).1 (belowCheck sp).2 :=
    d.work.owned ⟨S, by simp, belowCheck_inside d.frame⟩
  have quiet {rs : List (Word × Nat)} {m : Memory} (keep : Changes (rs ++ seat.idle) u.mem m)
      (low : ∀ r ∈ rs, Part r (belowCheck sp)) : H.Quiet [belowCheck sp] u.mem m := by
    refine held.hidden.quiet (keep.parts fun q mem => ?_) fun r mem =>
      List.mem_singleton.mp mem ▸ ownBelow
    rcases List.mem_append.mp mem with mem | mem
    · exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), low q mem⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have blockLow : ∀ r ∈ spots (cacheSp sp) [CacheVerify.block], Part r (belowCheck sp) := by
    intro r mem
    obtain rfl : r = (cacheSp sp + CacheVerify.block.1, CacheVerify.block.2) := by
      simpa [spots] using mem
    rw [BitVec.add_assoc]
    exact below_part _ _ (by decide)
  -- The checker goes on behind the direct call.
  have joined {ok : Bool} {w : State} (go : Judging p H lib post sp u ok)
      (site : CallSite (cacheSp sp + 112#64) t.regs (t.regs 1) w)
      (bit : w.regs 10 = if ok then 1 else 0) (keep : H.Quiet [belowCheck sp] u.mem w.mem) :
      Served p lib post w := by
    have work := d.work.quiet keep fun r mem =>
      List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
    obtain ⟨pc, regs, mem⟩ := w
    obtain ⟨at_, top, kept⟩ := site
    rw [call.link] at at_
    dsimp only at *
    subst at_
    obtain ⟨x, more, pc, mem', same⟩ := checkerJoined (r := regs) (ses.code work)
    refine .code more (go x ⟨pc, ?_, fun j own => ?_⟩ ((same 10 (by decide)).trans bit)
      (mem' ▸ keep))
    · rw [same 2 (by decide), top, BitVec.add_assoc]
      exact BitVec.add_zero sp
    · refine (same j ?_).trans ((kept j own).trans (call.kept j own))
      rintro rfl
      exact absurd own (by decide)
  refine .code path (CacheVerifyEcdsa.probe held.sha held.lookup r
    (fun found v site bit mem => ?_) fun found v miss => ?_)
  · rw [found, Bool.true_or] at next
    exact joined next site bit (quiet (call.mem ▸ mem) blockLow)
  rw [found, Bool.false_or] at next
  -- The function of the generic class jumps to the method of the key.
  let low : Word × Nat := verifyRange (sp + 18446744073709551312#64)
  have lowEq : low = (sp + 18446744073709501136#64, 50368) := by
    refine Prod.ext ?_ rfl
    change sp + 18446744073709551312#64 - 50176#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have lowPart : Part low (belowCheck sp) := lowEq ▸ below_part _ _ (by decide)
  have lowOwn : Span p.writable low.1 low.2 :=
    (ses.stack (lowPart.trans (belowCheck_inside d.frame))).2
  have mem1 : Changes (spots (cacheSp sp) [CacheVerify.block] ++ seat.idle) u.mem v.mem :=
    call.mem ▸ miss.mem
  have work1 := d.work.quiet (quiet mem1 blockLow) fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
  have code1 (c : CacheCode) := CoreTaproot.codeLater ses.write work1 (held.linked c)
  have inBase : Part (sp + 18446744073709551472#64 + Eval.WitnessHash.below.1, 4128) S := by
    rw [BitVec.add_assoc]
    exact (below_part _ _ (by decide)).trans (belowCheck_inside d.frame)
  have env : Hasher.Env CacheBase.ecdsa p (sp + 18446744073709551472#64) v.mem := by
    refine ⟨code1 .ecdsaBase, fun c => code1 (.service c), ?_, (ses.stack inBase).1,
      (ses.stack inBase).2⟩
    have := d.frame.aligned
    rw [BitVec.toNat_add]
    have even : (18446744073709551472#64).toNat % 16 = 0 := by decide
    omega
  have start1 : v = ⟨coreRV64VerifyECDSASignatureBase, v.regs, v.mem⟩ := by
    have pc := miss.call.pc
    obtain ⟨pc', regs, mem⟩ := v
    obtain rfl : pc' = coreRV64VerifyECDSASignatureBase := pc
    rfl
  obtain ⟨u2, path2, passed, b0, b1, b2⟩ := CacheBase.ecdsaPassed (r := v.regs) env
    (by rw [miss.call.top, BitVec.add_assoc]; rfl)
    ⟨ses.slotRead.2, (ses.slotAway.mono inBase).reads⟩ (ses.slot work1)
    ⟨ses.tls.2, (ses.away.mono inBase).reads⟩ ses.tls.1
  rw [← start1] at path2
  have base2 : Changes [low] v.mem u2.mem := by
    refine passed.mem.parts fun q mem => ⟨_, List.mem_singleton_self _, ?_⟩
    obtain rfl : q = (sp + 18446744073709551472#64 + 0#64, 32) := by simpa [spots] using mem
    rw [lowEq, BitVec.add_zero]
    have := Part.at_ (s := (sp + 18446744073709501136#64, 50368)) 50336#64 32
      (by decide : (50336#64).toNat + 32 ≤ 50368)
    rwa [BitVec.add_assoc] at this
  have total {m : Memory} (more : Changes [low] v.mem m) : H.Quiet [belowCheck sp] u.mem m := by
    refine quiet (rs := spots (cacheSp sp) [CacheVerify.block] ++ [low])
      ((mem1.mono fun q mem => ?_).trans (more.mono fun q mem => ?_)) fun q mem => ?_
    · rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (List.mem_append_left _ mem)
      · exact List.mem_append_right _ mem
    · exact List.mem_append_left _ (List.mem_append_right _ mem)
    · rcases List.mem_append.mp mem with mem | mem
      · exact blockLow q mem
      · exact List.mem_singleton.mp mem ▸ lowPart
  have work2 := d.work.quiet (total base2) fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
  have inner : StackFrame S 50176 192 (sp + 18446744073709551312#64) := by
    have middle : StackFrame S 50368 112 (cacheSp sp) :=
      d.frame.callee (by rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) (by decide)
        (by decide) (by decide)
    exact middle.callee (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide) (by decide)
  refine .code path2 ((d.job (back := CacheVerifyEcdsa.here + 132#64) (d.keeps (total base2)) inner
    lowPart (by decide)).served (g := v.regs) work2
    ⟨passed.pc, rfl, passed.link.trans miss.call.link, ?_, passed.kept⟩ (b0.trans miss.keyArg)
    (b1.trans miss.hashArg) (b2.trans miss.vecArg) fun w site bit change => ?_)
  · rw [passed.top, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have site' : CallSite (cacheSp sp) (CacheVerifyEcdsa.live t.regs (cacheSp sp) cell)
      (CacheVerifyEcdsa.here + 132#64) w :=
    ⟨site.pc, by rw [site.top, BitVec.add_assoc]; rfl, fun j mem =>
      (site.kept j mem).trans (miss.call.kept j mem)⟩
  have delta : Changes [low] v.mem w.mem := base2.trans change
  obtain ⟨x, more, last, mem, bit'⟩ := miss.back r site' bit delta lowOwn
    (by
      rw [lowEq]
      have := Apart.behind (a := sp + 18446744073709501136#64) (n := 112) (k := 50368) 50368#64
        (by decide) (by decide)
      rw [BitVec.add_assoc] at this
      exact this.symm)
    (ses.away.mono (lowPart.trans (belowCheck_inside d.frame)))
    ((CoreTaproot.HeldRange.apart held.object).mono (lowPart.trans (belowCheck_inside d.frame)))
  exact .code more (joined next last bit' (mem ▸ total delta))

/-- The checker verifies the signature as its class does. -/
theorem Digested.served {ctx : CheckContext}
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (object : CheckerObject p H S base checker table tx index prepared)
    (kind : EcdsaClass p H lib S base checker table ctx.cache)
    (next : Judging p H lib post sp u (ctx.knowsEcdsa digest key body ||
      Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  have method : readLE u.mem checker 8 = table := by
    have := object.field d.work 0 8 (by decide)
    rw [show checker + BitVec.ofNat 64 0 = checker from BitVec.add_zero checker] at this
    exact this.trans object.method
  have read := first_access object.read object.even 8 (by decide) (by decide)
  have entry := d.work.read object.entryOwn object.entryAway.reads
  obtain ⟨idle, kind⟩ := kind
  cases kind with
  | generic none quiet own =>
    rw [CheckContext.knowsEcdsa_plain none, Bool.false_or] at next
    exact d.generic method read (entry.trans own) object.entryRead next
  | caching cache seat some quiet own held =>
    simp only [CheckContext.knowsEcdsa, some] at next
    exact d.caching held method read (entry.trans own) object.entryRead next

end BtcLean.Impl.ISA.RV64.CoreSpend
