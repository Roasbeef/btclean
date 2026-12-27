import BtcLean.Impl.ISA.RV64.CacheVerifyEcdsaMain
import BtcLean.Impl.ISA.RV64.CoreCheckerBase
import BtcLean.Impl.ISA.RV64.CoreCheckerIndirect
import BtcLean.Impl.ISA.RV64.CoreCheckerObject
import BtcLean.Impl.ISA.RV64.CoreCheckerShort
import BtcLean.Impl.ISA.RV64.CoreVerifierClass

/-!
  # The RV64 ECDSA checker verifies a signature

  The generic class calls CPubKey::Verify directly. The caching class first
  looks for the signature in its cache. It calls the function of the generic
  class if the cache does not have the signature.

  Checked claims:
  * Both classes return to the same place with the verdict in A0.
  * `Digested.answered`: the same for the contract of the whole caching
    verifier.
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

/-- The checker after the digest call. -/
structure Digested (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (cell sp checker a : Word) (mine : List (Word × Nat)) (k : Nat)
    (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (key digest body : List UInt8) (u : State) : Prop
    extends VerifierOperands p H S base sp a mine k key digest body u.mem where
  /-- The program. -/
  ses : Session p H lib S base cell
  /-- The context of libsecp256k1. -/
  held : SecpHeld p H S base
  /-- The contract of libsecp256k1. -/
  cover : lib.Covers (secpLibrary p encode sig)
  /-- The object layouts determine their values. -/
  faithful : Faithful encode sig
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
  refine .code path ((d.job d.ses d.held d.cover d.faithful d.bytes inner part (by decide)).served
    (g := u.regs) d.work
    ⟨call.pc, call.mem, call.link, call.top.trans back, call.kept⟩ b0 b1 b2
    fun w site bit change => ?_)
  rw [← back] at site
  exact next w site bit (Heap.Quiet.changes (change.parts fun r mem =>
    ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ part⟩) fun r mem =>
      List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, belowCheck_inside d.frame⟩)

/-- The caching class calls its verifier. -/
private theorem Digested.asked (d : Digested p H lib S base cell sp checker a mine k encode sig key
      digest body u)
    (method : readLE u.mem checker 8 = table) (read : DataAccess p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreRV64CachingVerifyECDSASignatureBase)
    (read2 : DataAccess p.readable (table + 48#64) 8)
    (next : ∀ t, Calling sp u.regs u.mem coreRV64CachingVerifyECDSASignatureBase
      (checkRule + 396) t → (∀ {seat : CacheSeat} {cache : SignatureCache},
        CacheRefers p H S base checker seat cache →
          CacheVerifyEcdsa.Request p (cacheSp sp) cell t seat cache checker (sp + 8#64) a
            (sp + 64#64) (sp + 32#64) digest key body) → Served p lib post t) :
    Served p lib post u := by
  have start : u = ⟨checkRule + 316, u.regs, u.mem⟩ := by
    have pc := d.pc
    obtain ⟨pc', regs, mem⟩ := u
    obtain rfl : pc' = checkRule + 316 := pc
    rfl
  obtain ⟨t, path, call, a0, a1, a2, a3⟩ := checkerCached (d.ses.code d.work) d.top d.this d.vecAt
    d.digestAt d.keyAt method read entry read2
  rw [← start] at path
  exact .code path (next t call fun held =>
    d.toVerifierOperands.request d.ses held call a0 a1 a2 a3)

/-- Behind the verifier the checker goes on as after the direct call. -/
private theorem Digested.joined {ok : Bool} {t w : State}
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (call : Calling sp u.regs u.mem coreRV64CachingVerifyECDSASignatureBase (checkRule + 396) t)
    (go : Judging p H lib post sp u ok) (site : CallSite sp t.regs (t.regs 1) w)
    (bit : w.regs 10 = if ok then 1 else 0) (keep : H.Quiet [belowCheck sp] u.mem w.mem) :
    Served p lib post w := by
  have work := d.work.quiet keep fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
  obtain ⟨pc, regs, mem⟩ := w
  obtain ⟨at_, top, kept⟩ := site
  rw [call.link] at at_
  dsimp only at *
  subst at_
  obtain ⟨x, more, pc, mem', same⟩ := checkerJoined (r := regs) (d.ses.code work)
  refine .code more (go x ⟨pc, (same 2 (by decide)).trans top, fun j own => ?_⟩
    ((same 10 (by decide)).trans bit) (mem' ▸ keep))
  refine (same j ?_).trans ((kept j own).trans (call.kept j own))
  rintro rfl
  exact absurd own (by decide)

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
  refine d.asked method read entry read2 fun t call request => ?_
  have r := request held.toCacheRefers
  have ses := d.ses
  have shape : cacheSp sp + 112#64 = sp := by
    rw [BitVec.add_assoc]; exact BitVec.add_zero sp
  have inS := (cacheBlock_part (sp := sp)).trans (belowCheck_inside d.frame)
  have ownBelow : H.Owned u.mem (belowCheck sp).1 (belowCheck sp).2 :=
    d.work.owned ⟨S, by simp, belowCheck_inside d.frame⟩
  have quiet {o : Word × Nat} {m : Memory}
      (keep : Changes (spots (cacheSp sp) [o] ++ seat.idle) u.mem m)
      (low : Part (cacheSp sp + o.1, o.2) (belowCheck sp)) : H.Quiet [belowCheck sp] u.mem m := by
    refine held.hidden.quiet (keep.parts fun q mem => ?_) fun r mem =>
      List.mem_singleton.mp mem ▸ ownBelow
    rcases List.mem_append.mp mem with mem | mem
    · obtain rfl : q = (cacheSp sp + o.1, o.2) := by simpa [spots] using mem
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), low⟩
    · exact ⟨q, List.mem_append_right _ mem, .refl⟩
  have there := held.point d.work inS ses.guard
  rw [← call.mem] at there
  refine CacheVerifyEcdsa.probe held.sha held.lookup r there
    (fun found v site bit mem => ?_) fun found v miss => ?_
  · rw [found, Bool.true_or] at next
    exact d.joined call next (shape ▸ site) bit (quiet (call.mem ▸ mem) cacheBlock_part)
  rw [found, Bool.false_or] at next
  -- The function of the generic class jumps to the method of the key.
  have mem1 : H.Quiet [belowCheck sp] u.mem v.mem := quiet (call.mem ▸ miss.mem) cacheBlock_part
  refine d.toVerifierOperands.based ses d.held d.cover d.faithful held.linked mem1 miss.call
    miss.vecArg miss.keyArg miss.hashArg fun w site bit change => ?_
  have own : Span p.writable (cacheSp sp + underCache.1) underCache.2 :=
    (ses.stack (underCache_part.trans (belowCheck_inside d.frame))).2
  have change' : Changes [(cacheSp sp + underCache.1, underCache.2)] v.mem w.mem := by
    simpa [spots] using change
  obtain ⟨x, more, last, mem, bit'⟩ := miss.back r site bit (fun _ => there.store) change' own
    (by
      have := Apart.behind (a := cacheSp sp + underCache.1) (n := 112) (k := 50368) 50368#64
        (by decide) (by decide)
      rw [BitVec.add_assoc] at this
      simpa using this.symm)
    (ses.away.mono (underCache_part.trans (belowCheck_inside d.frame)))
    ((CoreTaproot.HeldRange.apart held.object).mono
      (underCache_part.trans (belowCheck_inside d.frame)))
  refine .code more (d.joined call next (shape ▸ last) bit' (mem ▸ mem1.trans ?_))
  have work1 := d.work.quiet mem1 fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
  exact Heap.Quiet.changes (change'.parts fun q mem =>
    ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ underCache_part⟩) fun r mem =>
      List.mem_singleton.mp mem ▸ work1.owned ⟨S, by simp, belowCheck_inside d.frame⟩

/-- The caching class gives the verdict on every signature if its verifier does.
The caller does not see the entries of the cache. -/
theorem Digested.answered {place : Word} {cache : SignatureCache}
    (d : Digested p H lib S base cell sp checker a mine k encode sig key digest body u)
    (refers : CacheRefers p H S base checker (.salts place) cache)
    (cover : lib.Covers (ecdsaAnswers p H place cache))
    (method : readLE u.mem checker 8 = table) (read : DataAccess p.readable checker 8)
    (entry : readLE u.mem (table + 48#64) 8 = coreRV64CachingVerifyECDSASignatureBase)
    (read2 : DataAccess p.readable (table + 48#64) 8)
    (next : Judging p H lib post sp u (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  refine d.asked method read entry read2 fun t call request => ?_
  have c : EcdsaCall p H place cache S base cell sp checker a mine k key digest body t :=
    ⟨⟨lib, d.ses⟩, d.held, refers.linked, call.mem ▸ d.toVerifierOperands,
      CoreTaproot.HeldRange.apart refers.object, request refers⟩
  refine .cover cover ⟨_, _, _, _, _, _, _, _, _, _, _, c⟩ fun w answer => ?_
  obtain ⟨site, bit, change⟩ := answer
  rw [c.verdict] at bit
  rw [call.top] at site change
  rw [call.mem] at change
  exact d.joined call next site bit (Heap.Quiet.changes change fun r mem =>
    List.mem_singleton.mp mem ▸ d.work.owned ⟨S, by simp, belowCheck_inside d.frame⟩)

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
  | answered place cache none quiet own cover refers =>
    rw [CheckContext.knowsEcdsa_plain none, Bool.false_or] at next
    exact d.answered refers cover method read (entry.trans own) object.entryRead next

end BtcLean.Impl.ISA.RV64.CoreSpend
