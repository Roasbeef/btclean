import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaMain
import BtcLean.Impl.ISA.X86.CheckSigCheckerBase
import BtcLean.Impl.ISA.X86.CheckSigCheckerIndirect
import BtcLean.Impl.ISA.X86.CheckSigVerifierClass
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
  * `Digested.answered`: the same for the contract of the whole caching
    verifier.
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
open CoreTaproot (Caller Caller.apart)
open StackBlock (spots)

set_option maxRecDepth 65536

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

/-- The copy of the signature can be read. -/
private theorem Digested.read (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body) :
    UserSpan p.readable a body.length :=
  z.ses.readable d.work (r := (a, body.length))
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .head (Nat.le_succ _)⟩
    (by have := z.bound; dsimp only; omega)

/-- The operands that the checker passes on. -/
private theorem Digested.operands (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body) :
    VerifierOperands p H S base sp a ((a, body.length + 1) :: mine) k key digest body u.mem where
  frame := z.frame
  shape := z.shape
  work := d.work
  bytes := ⟨d.keyBytes, d.dig, d.vec⟩
  read := d.read z
  own := ⟨_, List.mem_cons_self, .head (Nat.le_succ _)⟩
  short := z.bound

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
    List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, belowCheck_inside z.frame⟩
  have step : Changes [belowCheck sp] u.mem v.mem := link.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, link_part r mem⟩
  have quiet := Heap.Quiet.changes step ownBelow
  have work := d.work.quiet quiet fun r mem => List.mem_singleton.mp mem ▸ belowCheck_inside z.frame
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
  refine .code path ((((d.operands z).keeps quiet).job (back := checkRule + 432) z.ses z.held
    z.cover z.faithful inner part (by decide) (by rw [← top, ← call.top]; exact call.link)).served
      (q := u.regs) work call.pc
    (call.top.trans top) call.tls (path.direction.trans d.direction) call.kept b7 b6 b2
    fun w site bit change => ?_)
  rw [← back] at site
  exact next w site bit (Heap.Quiet.changes (step.trans (change.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ part⟩)) ownBelow)

/-- The caching class calls its verifier. -/
private theorem Digested.asked
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (method : readLE u.mem checker 8 = table) (read : UserSpan p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreAMD64CachingVerifyECDSASignatureBase)
    (read2 : UserSpan p.readable (table + 48#64) 8)
    (next : ∀ t, Calling sp fs u.regs u.mem coreAMD64CachingVerifyECDSASignatureBase
      (checkRule + 600) t → H.Quiet [belowCheck sp] u.mem t.mem →
      VerifierOperands p H S base sp a ((a, body.length + 1) :: mine) k key digest body t.mem →
      (∀ {seat : CacheSeat} {cache : SignatureCache}, CacheRefers p H S base checker seat cache →
        CacheVerifyEcdsa.Request p (cacheSp sp) t seat cache checker (sp + 16#64) a (sp + 80#64)
          (sp + 48#64) digest key body) → Served p lib post t) :
    Served p lib post u := by
  have start : u = ⟨checkRule + 393, u.regs, u.flags, u.mem, fs⟩ := by
    have pc := d.pc
    have tls := d.tls
    obtain ⟨pc', regs, flags, mem, seg⟩ := u
    obtain rfl : pc' = checkRule + 393 := pc
    obtain rfl : seg = fs := tls
    rfl
  obtain ⟨-, t, path, call, a7, a6, a2, a1⟩ := askCached (f := u.flags) (fs := fs)
    (z.ses.code d.work) (z.frame.room z.ses (by decide)) d.top d.bp d.this d.digestAt d.vecAt
    d.keyAt method read entry read2
  rw [← start] at path
  have link : Changes (spots sp [(18446744073709551608#64, 8)]) u.mem t.mem :=
    call.changes .refl ⟨_, List.mem_cons_self, by decide⟩
  have quiet : H.Quiet [belowCheck sp] u.mem t.mem := Heap.Quiet.changes
    (link.parts fun r mem => ⟨_, List.mem_singleton_self _, link_part r mem⟩) fun r mem =>
      List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, belowCheck_inside z.frame⟩
  have operands := (d.operands z).keeps quiet
  exact .code path (next t call quiet operands fun held =>
    operands.request z.ses held call (path.direction.trans d.direction) a7 a6 a2 a1)

/-- Behind the verifier the checker goes on as after the direct call. -/
private theorem Digested.joined {ok : Bool} {t w : State}
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (call : Calling sp fs u.regs u.mem coreAMD64CachingVerifyECDSASignatureBase
      (checkRule + 600) t) (go : Judging p H lib post fs sp u ok)
    (site : CallSite sp fs t.regs (checkRule + 600) w)
    (bit : (w.regs 0).truncate 8 = if ok then (1 : BitVec 8) else 0)
    (keep : H.Quiet [belowCheck sp] u.mem w.mem) : Served p lib post w := by
  have code := z.ses.code (d.work.quiet keep fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside z.frame)
  obtain ⟨pc, regs, flags, mem, seg⟩ := w
  obtain ⟨at_, high, kept, tls, df⟩ := site
  dsimp only at *
  subst at_ tls
  obtain ⟨-, x, more, rfl⟩ := cachedJoined (r := regs) (f := flags) (fs := seg) code
  exact .code more (go _ ⟨rfl, high, fun j own => (kept j own).trans (call.kept j own), rfl, df⟩
    bit keep)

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
  have ses := z.ses
  refine d.asked z method read entry read2 fun t call first d2 request => ?_
  have r := request held.toCacheRefers
  have shape : cacheSp sp + 96#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have top : sp - 8 = cacheSp sp + 88#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]; rfl
  have linked : readLE t.mem (cacheSp sp + 88#64) 8 = checkRule + 600 := by
    rw [← top, ← call.top, call.link]
  have inS := (cacheBlock_part (sp := sp)).trans (belowCheck_inside z.frame)
  have ownBelow : ∀ r ∈ [belowCheck sp], H.Owned t.mem r.1 r.2 := fun r mem =>
    List.mem_singleton.mp mem ▸ d2.work.owned ⟨S, by simp, belowCheck_inside z.frame⟩
  have quiet {m : Memory}
      (keep : Changes (spots (cacheSp sp) [CacheVerify.owned 88] ++ seat.idle) t.mem m) :
      H.Quiet [belowCheck sp] u.mem m := by
    refine first.trans (held.hidden.quiet (keep.parts fun q mem => ?_) ownBelow)
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : q = (cacheSp sp + (CacheVerify.owned 88).1, (CacheVerify.owned 88).2) := by
        simpa [spots] using mem
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
        .trans (.head (by decide)) cacheBlock_part⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have there := held.point d2.work inS ses.guard
  rw [← call.tls] at there
  refine CacheVerifyEcdsa.probe held.sha held.lookup r there
    (fun found v site bit mem => ?_) fun found v miss => ?_
  · rw [found, Bool.true_or] at next
    rw [linked, shape, call.tls] at site
    exact d.joined z call next site bit (quiet mem)
  rw [found, Bool.false_or] at next
  have mem1 : H.Quiet [belowCheck sp] u.mem v.mem := quiet miss.mem
  obtain ⟨heap, inner⟩ := miss.call
  rw [call.tls] at inner
  refine (d.operands z).based ses z.held z.cover z.faithful held.linked mem1 inner miss.direction
    miss.vecArg miss.keyArg miss.hashArg fun w site bit change => ?_
  have below := (underCache_part (sp := sp)).trans (belowCheck_inside z.frame)
  have own : UserSpan p.writable (cacheSp sp + underCache.1) underCache.2 :=
    span_part (r := (cacheSp sp + underCache.1, underCache.2)) ses.write below (by norm_num)
  have change' : Changes [(cacheSp sp + underCache.1, underCache.2)] v.mem w.mem := by
    simpa [spots] using change
  obtain ⟨x, more, last, mem, bit'⟩ := miss.back r (call.tls.symm ▸ site) bit
    (fun _ => there.store) change' own
    (by
      have := Apart.behind (a := cacheSp sp + underCache.1) (n := 96) (k := 57520) 57520#64
        (by decide) (by decide)
      rw [BitVec.add_assoc] at this
      simpa using this.symm)
    (call.tls.symm ▸ ses.away.mono below) ((Caller.apart held.object).mono below)
  rw [linked, shape, call.tls] at last
  refine .code more (d.joined z call next last bit' (mem ▸ mem1.trans ?_))
  have work1 := d.work.quiet mem1 fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside z.frame
  exact Heap.Quiet.changes (change'.parts fun q mem =>
    ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ underCache_part⟩) fun r mem =>
      List.mem_singleton.mp mem ▸ work1.owned ⟨S, by simp, belowCheck_inside z.frame⟩

/-- The caching class gives the verdict on every signature if its verifier does.
The caller does not see the entries of the cache. -/
theorem Digested.answered {place : Word} {cache : SignatureCache}
    (d : Digested H S base k fs sp checker a mine key digest body u)
    (z : VerifySetting p H lib S base fs sp encode sig key body)
    (refers : CacheRefers p H S base checker (.salts place) cache)
    (cover : lib.Covers (ecdsaAnswers p H place cache))
    (method : readLE u.mem checker 8 = table) (read : UserSpan p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreAMD64CachingVerifyECDSASignatureBase)
    (read2 : UserSpan p.readable (table + 48#64) 8)
    (next : Judging p H lib post fs sp u (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  refine d.asked z method read entry read2 fun t call first d2 request => ?_
  have c : EcdsaCall p H place cache S base sp checker a ((a, body.length + 1) :: mine) k key
      digest body t :=
    ⟨⟨lib, call.tls ▸ z.ses⟩, z.held, refers.linked, d2, Caller.apart refers.object,
      request refers⟩
  refine .cover cover ⟨_, _, _, _, _, _, _, _, _, _, c⟩ fun w answer => ?_
  obtain ⟨site, bit, change⟩ := answer
  rw [c.verdict] at bit
  have back : t.regs 4 + 8 = sp := by rw [call.top]; exact BitVec.sub_add_cancel sp 8
  rw [back, call.link, call.tls] at site
  rw [back] at change
  exact d.joined z call next site bit (first.trans (Heap.Quiet.changes change fun r mem =>
    List.mem_singleton.mp mem ▸ d2.work.owned ⟨S, by simp, belowCheck_inside z.frame⟩))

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
  | answered place cache none quiet own cover refers =>
    rw [CheckContext.knowsEcdsa_plain none, Bool.false_or] at next
    exact d.answered z refers cover method read (entry.trans own) object.entryRead next

end BtcLean.Impl.ISA.X86.CheckSig
