import BtcLean.Impl.ISA.X86.CacheBase
import BtcLean.Impl.ISA.X86.CacheRefers
import BtcLean.Impl.ISA.X86.CacheVerifyEcdsaRequest
import BtcLean.Impl.ISA.X86.CheckSigCheckerOperands

/-!
  # The x86-64 ECDSA checker calls its caching verifier

  The caching verifier has its frame below the frame of the checker. After a
  miss it calls the function of the generic class, which jumps to the method
  of the key.

  Checked claims:
  * The call meets the conditions of the caching verifier.
  * The function of the generic class returns the verdict on the signature.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open BtcLean.Secp256k1
open Core (CacheSeat)
open Core.SecpParse (Faithful)
open CoreTaproot (codeLater)
open Hasher (user)
open StackBlock (Foreign spots)

set_option maxRecDepth 65536

/-- The stack pointer of the caching verifier. -/
abbrev cacheSp (sp : Word) : Word := sp + 18446744073709551520#64

/-- The stack below the frame of the caching verifier, measured from its stack
pointer. -/
abbrev underCache : Word × Nat := (18446744073709494096#64, 57520)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp checker a : Word} {mine : List (Word × Nat)} {k : Nat}
  {t v : State} {post : State → Prop} {key digest body : List UInt8} {g : Nat → Word}
  {seat : CacheSeat} {cache : SignatureCache} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64}

/-- The block of the caching verifier lies below the frame of the checker. -/
theorem cacheBlock_part :
    Part (cacheSp sp + (CacheVerify.block 88).1, (CacheVerify.block 88).2) (belowCheck sp) := by
  rw [BitVec.add_assoc]
  exact below_part _ _ (by decide)

/-- So does the stack of the function of the generic class. -/
theorem underCache_part :
    Part (cacheSp sp + underCache.1, underCache.2) (belowCheck sp) := by
  rw [BitVec.add_assoc]
  exact below_part _ _ (by decide)

/-- The call of the caching verifier meets its conditions. -/
theorem VerifierOperands.request
    (d : VerifierOperands p H S base sp a mine k key digest body t.mem)
    (ses : Session p H lib S base fs) (held : CacheRefers p H S base checker seat cache)
    (call : Calling sp fs g m coreAMD64CachingVerifyECDSASignatureBase (checkRule + 600) t)
    (df : t.directionFlag = false) (a7 : t.regs 7 = checker) (a6 : t.regs 6 = sp + 16#64)
    (a2 : t.regs 2 = sp + 80#64) (a1 : t.regs 1 = sp + 48#64) :
    CacheVerifyEcdsa.Request p (cacheSp sp) t seat cache checker (sp + 16#64) a (sp + 80#64)
      (sp + 48#64) digest key body := by
  have small := keyShort d.shape
  have part := cacheBlock_part (sp := sp)
  have inS := part.trans (belowCheck_inside d.frame)
  have area {o : Word} {n : Nat} (fit : (o + 61440#64).toNat + n ≤ 61440 + 224)
      (one : 61440 ≤ (o + 61440#64).toNat) :
      Foreign (user p) (CacheVerify.block 88) (cacheSp sp) (sp + o) n :=
    ⟨span_part ses.read (d.frame.slot o n fit) (by dsimp only; omega),
      ((below_apart o n one (by omega)).mono part).reads⟩
  have code (c : CacheCode) := codeLater ses.write d.work (held.linked c)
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
      · have := d.frame.aligned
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
    held := by rw [tls]; exact held.point d.work inS ses.guard
    hashArea := area (by decide) (by decide)
    hashBytes := d.bytes.digest
    vecArea := area (by decide) (by decide)
    first := d.bytes.vec.first
    last := by rw [BitVec.add_assoc]; exact d.bytes.vec.last
    short := by have := d.short; omega
    sigArea := ⟨d.read, (d.away.mono inS).reads⟩
    sigBytes := d.bytes.vec.body
    valid := Spend.hasKeyLength_iff.mpr d.shape
    keyArea := (area (o := 80#64) (n := 65) (by decide) (by decide)).head _ small
    keyBytes := d.bytes.key }

/-- The function of the generic class, called by the caching verifier, returns
the verdict on the signature. -/
theorem VerifierOperands.based
    (d : VerifierOperands p H S base sp a mine k key digest body m)
    (ses : Session p H lib S base fs) (held : SecpHeld p H S base)
    (cover : lib.Covers (secpLibrary p encode sig)) (faithful : Faithful encode sig)
    (code : ∀ c : CacheCode, Mapped c.base c.code base ∧
      UserSpan p.executable c.base c.code.size)
    (keep : H.Quiet [belowCheck sp] m v.mem)
    (call : Calling (cacheSp sp) fs g heap coreAMD64VerifyECDSASignatureBase
      (CacheVerifyEcdsa.here + 161#64) v) (df : v.directionFlag = false)
    (a6 : v.regs 6 = sp + 16#64) (a2 : v.regs 2 = sp + 80#64) (a1 : v.regs 1 = sp + 48#64)
    (next : ∀ w, CallSite (cacheSp sp) fs g (CacheVerifyEcdsa.here + 161#64) w →
      (w.regs 0).truncate 8 =
        (if Ecdsa.verifyEncoded false key body digest then (1 : BitVec 8) else 0) →
        Changes (spots (cacheSp sp) [underCache]) v.mem w.mem → Served p lib post w) :
    Served p lib post v := by
  let low : Word × Nat := verifyRange (sp + 18446744073709551344#64)
  have lowEq : low = (sp + 18446744073709494000#64, 57520) := by
    refine Prod.ext ?_ rfl
    change sp + 18446744073709551344#64 - 57344#64 = _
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
  have code1 (c : CacheCode) := codeLater ses.write work1 (code c)
  have at0 : sp + 18446744073709551488#64 - BitVec.ofNat 64 0 = sp + 18446744073709551488#64 :=
    BitVec.sub_zero _
  have inBase : Part (sp + 18446744073709551488#64, 32) S :=
    (below_part _ _ (by decide)).trans (belowCheck_inside d.frame)
  have room : StackRoom p 0 24 8 (sp + 18446744073709551488#64) := by
    refine ⟨?_, by
      rw [at0]
      exact span_part (r := (sp + 18446744073709551488#64, 32)) ses.read inBase (by norm_num), ?_⟩
    · have := d.frame.aligned
      rw [BitVec.toNat_add]
      have even : (18446744073709551488#64).toNat % 16 = 0 := by decide
      omega
    · rw [at0]
      exact span_part (r := (sp + 18446744073709551488#64, 24)) ses.write
        ((Part.head (by decide)).trans inBase) (by norm_num)
  have start : v = ⟨coreAMD64VerifyECDSASignatureBase, v.regs, v.flags, v.mem, fs⟩ := by
    have pc := call.pc
    have tls := call.tls
    obtain ⟨pc', regs, flags, mem, seg⟩ := v
    obtain rfl : pc' = coreAMD64VerifyECDSASignatureBase := pc
    obtain rfl : seg = fs := tls
    rfl
  have low1 : cacheSp sp - 8 = sp + 18446744073709551512#64 := by
    rw [linkSlot_eq, BitVec.add_assoc]; rfl
  obtain ⟨-, u, path, passed, b7, b6, b2⟩ := CacheBase.ecdsaPassed (r := v.regs) (f := v.flags)
    (fs := fs) (code1 .ecdsaBase) room
    (by rw [call.top, low1, BitVec.add_assoc]; rfl) ses.tls
    (by rw [at0]; exact (ses.away.mono inBase).reads)
  rw [← start] at path
  have first : Changes [low] v.mem u.mem := by
    refine passed.mem.parts fun q mem => ⟨_, List.mem_singleton_self _, ?_⟩
    obtain rfl : q = (sp + 18446744073709551488#64 + 0#64, 24) := by simpa [spots] using mem
    rw [lowEq, BitVec.add_zero]
    have := Part.at_ (s := (sp + 18446744073709494000#64, 57520)) 57488#64 24
      (by decide : (57488#64).toNat + 24 ≤ 57520)
    rwa [BitVec.add_assoc] at this
  have total : H.Quiet [belowCheck sp] m u.mem := by
    refine keep.trans (Heap.Quiet.changes (first.parts fun q mem =>
      ⟨_, List.mem_singleton_self _, List.mem_singleton.mp mem ▸ lowPart⟩) fun r mem =>
        work1.owned ⟨S, List.mem_cons_self, inside r mem⟩)
  have inner : StackFrame S 57344 176 (sp + 18446744073709551344#64) := by
    have middle : StackFrame S 57520 96 (cacheSp sp) :=
      d.frame.callee (by rw [BitVec.add_assoc]; exact (BitVec.add_zero sp).symm) (by decide)
        (by decide) (by decide)
    exact middle.callee (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide) (by decide)
  have top : u.regs 4 = sp + 18446744073709551512#64 := by
    rw [passed.top, BitVec.add_assoc]; rfl
  have link : readLE u.mem (sp + 18446744073709551512#64) 8 =
      CacheVerifyEcdsa.here + 161#64 := by
    have : readLE u.mem (sp + 18446744073709551512#64) 8 =
        readLE v.mem (sp + 18446744073709551512#64) 8 := by
      refine passed.mem.read ?_
      have := StackBlock.clearSpot (os := [(0#64, 24)]) (sp + 18446744073709551488#64) 24#64 8
        (by decide)
      rwa [BitVec.add_assoc] at this
    rw [this, ← low1, ← call.top, call.link]
  have after := d.keeps total
  refine .code path ((after.job (back := CacheVerifyEcdsa.here + 161#64) ses held cover faithful
    inner lowPart (by decide) (by rw [BitVec.add_assoc]; exact link)).served (q := v.regs)
    after.work passed.pc (by rw [top, BitVec.add_assoc]; rfl) passed.tls
    (path.direction.trans df) passed.kept (b7.trans a2) (b6.trans a1) (b2.trans a6)
    fun w site bit change => ?_)
  exact next w ⟨site.pc, by rw [site.top, BitVec.add_assoc]; rfl, fun j mem =>
    (site.kept j mem).trans (call.kept j mem), site.tls, site.direction⟩ bit (first.trans change)

end BtcLean.Impl.ISA.X86.CheckSig
