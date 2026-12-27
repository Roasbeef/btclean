import BtcLean.Impl.ISA.RV64.CacheBase
import BtcLean.Impl.ISA.RV64.CacheRefers
import BtcLean.Impl.ISA.RV64.CacheVerifyEcdsaRequest
import BtcLean.Impl.ISA.RV64.CoreCheckerKey
import BtcLean.Impl.ISA.RV64.CoreCheckerOperands

/-!
  # The RV64 ECDSA checker calls its caching verifier

  The caching verifier has its frame below the frame of the checker. After a
  miss it calls the function of the generic class, which jumps to the method
  of the key.

  Checked claims:
  * The call meets the conditions of the caching verifier.
  * The function of the generic class returns the verdict on the signature.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1
open Core (CacheSeat)
open Core.SecpParse
open StackBlock (Foreign Within spots)

set_option maxRecDepth 65536

/-- The stack pointer of the caching verifier. -/
abbrev cacheSp (sp : Word) : Word := sp + 18446744073709551504#64

/-- The stack below the frame of the caching verifier, measured from its stack
pointer. -/
abbrev underCache : Word × Nat := (18446744073709501248#64, 50368)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp checker a : Word} {mine : List (Word × Nat)} {k : Nat}
  {t v : State} {post : State → Prop} {key digest body : List UInt8} {g : Nat → Word}
  {seat : CacheSeat} {cache : SignatureCache} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The block of the caching verifier lies below the frame of the checker. -/
theorem cacheBlock_part :
    Part (cacheSp sp + CacheVerify.block.1, CacheVerify.block.2) (belowCheck sp) := by
  rw [BitVec.add_assoc]
  exact below_part _ _ (by decide)

/-- So does the stack of the function of the generic class. -/
theorem underCache_part :
    Part (cacheSp sp + underCache.1, underCache.2) (belowCheck sp) := by
  rw [BitVec.add_assoc]
  exact below_part _ _ (by decide)

/-- The call of the caching verifier meets its conditions. -/
theorem VerifierOperands.request
    (d : VerifierOperands p H S base sp a mine k key digest body m)
    (ses : Session p H lib S base cell) (held : CacheRefers p H S base checker seat cache)
    (call : Calling sp g m coreRV64CachingVerifyECDSASignatureBase (checkRule + 396) t)
    (a0 : t.regs 10 = checker) (a1 : t.regs 11 = sp + 8#64) (a2 : t.regs 12 = sp + 64#64)
    (a3 : t.regs 13 = sp + 32#64) :
    CacheVerifyEcdsa.Request p (cacheSp sp) cell t seat cache checker (sp + 8#64) a (sp + 64#64)
      (sp + 32#64) digest key body := by
  have small := keyShort d.shape
  have part := cacheBlock_part (sp := sp)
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

/-- The function of the generic class, called by the caching verifier, returns
the verdict on the signature. -/
theorem VerifierOperands.based
    (d : VerifierOperands p H S base sp a mine k key digest body m)
    (ses : Session p H lib S base cell) (held : SecpHeld p H S base)
    (cover : lib.Covers (secpLibrary p encode sig)) (faithful : Faithful encode sig)
    (code : ∀ c : CacheCode, BtcLean.Impl.Btcd.RiscV.Text.Mapped c.base c.code base ∧
      TextAccess p c.base c.code.size)
    (keep : H.Quiet [belowCheck sp] m v.mem)
    (call : Calling (cacheSp sp) g v.mem coreRV64VerifyECDSASignatureBase
      (CacheVerifyEcdsa.here + 132#64) v)
    (a1 : v.regs 11 = sp + 8#64) (a2 : v.regs 12 = sp + 64#64) (a3 : v.regs 13 = sp + 32#64)
    (next : ∀ w, CallSite (cacheSp sp) g (CacheVerifyEcdsa.here + 132#64) w →
      w.regs 10 = (if Ecdsa.verifyEncoded false key body digest then 1 else 0) →
        Changes (spots (cacheSp sp) [underCache]) v.mem w.mem → Served p lib post w) :
    Served p lib post v := by
  let low : Word × Nat := verifyRange (sp + 18446744073709551312#64)
  have lowEq : low = (sp + 18446744073709501136#64, 50368) := by
    refine Prod.ext ?_ rfl
    change sp + 18446744073709551312#64 - 50176#64 = _
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have same : spots (cacheSp sp) [underCache] = [low] := by
    rw [lowEq]
    simp only [spots, List.map_cons, List.map_nil, BitVec.add_assoc]
    rfl
  rw [same] at next
  have lowPart : Part low (belowCheck sp) := lowEq ▸ below_part _ _ (by decide)
  have inside : ∀ r ∈ [belowCheck sp], Part r S := fun r mem =>
    List.mem_singleton.mp mem ▸ belowCheck_inside d.frame
  have work1 := d.work.quiet keep inside
  have code1 (c : CacheCode) := CoreTaproot.codeLater ses.write work1 (code c)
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
  have start : v = ⟨coreRV64VerifyECDSASignatureBase, v.regs, v.mem⟩ := by
    have pc := call.pc
    obtain ⟨pc', regs, mem⟩ := v
    obtain rfl : pc' = coreRV64VerifyECDSASignatureBase := pc
    rfl
  obtain ⟨u, path, passed, b0, b1, b2⟩ := CacheBase.ecdsaPassed (r := v.regs) env
    (by rw [call.top, BitVec.add_assoc]; rfl)
    ⟨ses.slotRead.2, (ses.slotAway.mono inBase).reads⟩ (ses.slot work1)
    ⟨ses.tls.2, (ses.away.mono inBase).reads⟩ ses.tls.1
  rw [← start] at path
  have first : Changes [low] v.mem u.mem := by
    refine passed.mem.parts fun q mem => ⟨_, List.mem_singleton_self _, ?_⟩
    obtain rfl : q = (sp + 18446744073709551472#64 + 0#64, 32) := by simpa [spots] using mem
    rw [lowEq, BitVec.add_zero]
    have := Part.at_ (s := (sp + 18446744073709501136#64, 50368)) 50336#64 32
      (by decide : (50336#64).toNat + 32 ≤ 50368)
    rwa [BitVec.add_assoc] at this
  have total : H.Quiet [belowCheck sp] m u.mem := by
    refine keep.trans (Heap.Quiet.changes (first.parts fun q mem =>
      ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ lowPart⟩) fun r mem =>
        work1.owned ⟨S, List.mem_cons_self, inside r mem⟩)
  have work2 := d.work.quiet total inside
  have inner : StackFrame S 50176 192 (sp + 18446744073709551312#64) := by
    have middle : StackFrame S 50368 112 (cacheSp sp) :=
      d.frame.callee (by rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) (by decide)
        (by decide) (by decide)
    exact middle.callee (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide) (by decide)
  refine .code path ((d.job (back := CacheVerifyEcdsa.here + 132#64) ses held cover faithful
    (d.keeps total) inner lowPart (by decide)).served (g := v.regs) work2
    ⟨passed.pc, rfl, passed.link.trans call.link, ?_, passed.kept⟩ (b0.trans a2)
    (b1.trans a3) (b2.trans a1) fun w site bit change => ?_)
  · rw [passed.top, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact next w ⟨site.pc, by rw [site.top, BitVec.add_assoc]; rfl, fun j mem =>
    (site.kept j mem).trans (call.kept j mem)⟩ bit (first.trans change)

end BtcLean.Impl.ISA.RV64.CoreSpend
