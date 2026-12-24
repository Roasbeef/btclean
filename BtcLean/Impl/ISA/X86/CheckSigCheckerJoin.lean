import BtcLean.Impl.ISA.Spend.KeyHashParses
import BtcLean.Impl.ISA.Spend.KeyShape
import BtcLean.Impl.ISA.X86.CheckSigCheckerVerdict
import BtcLean.Impl.ISA.X86.CheckSigHelper

/-!
  # x86-64 CheckECDSASignature for any script code

  The function meets the condition that EvalChecksig places on its virtual
  checker call.

  Checked claims:
  * The answer is the reference ECDSA check for every key and signature.
  * A key without a known form and an empty signature need no digest.
  * The digest function and the public key verifier are stated conditions.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion SpendContext)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {base : Memory}
  {fs sp vecSig ptrSig vecKey ptrKey checker table tx index cache : Word} {k need : Nat}
  {post : State → Prop} {version : SigVersion} {sig key code : List UInt8} {ctx : SpendContext}

/-- A key without a known form verifies nothing. -/
theorem checkEcdsa_shape (bad : ¬Spend.HasKeyShape key) :
    ctx.checkEcdsa sig key code version = false := by
  unfold SpendContext.checkEcdsa
  split
  · rfl
  · split
    · rfl
    · exact Spend.verifyEncoded_of_failed_parse (.inl (Spend.keyParses_of_bad_shape bad))

/-- The answer for a signature with a hash type byte. -/
theorem checkEcdsa_snoc {body : List UInt8} {last : UInt8} {digest : Hash256}
    (hash : ctx.ecdsaSighash code version last.toUInt32 = some digest) :
    ctx.checkEcdsa (body ++ [last]) key code version =
      Secp256k1.Ecdsa.verifyEncoded false key body digest.bytes := by
  simp [SpendContext.checkEcdsa, hash]

/-- CheckECDSASignature meets the condition of EvalChecksig. Its body has
the stack pointer `sp`. -/
theorem checkerCall (ses : Session p H lib (stackRange (sp + 224#64)) base fs)
    (outer : StackFrame (stackRange (sp + 224#64)) 65536 184 (sp + 224#64))
    (sigVec : Operand p H (stackRange (sp + 224#64)) base vecSig ptrSig sig)
    (sigSmall : sig.length ≤ 520)
    (keyVec : Operand p H (stackRange (sp + 224#64)) base vecKey ptrKey key)
    (object : CheckerObject p H (stackRange (sp + 224#64)) base checker table tx index cache)
    (ecdsa : version = .base ∨ version = .witnessV0)
    (hash : ∀ body last digest data cap, sig = body ++ [last] → Spend.HasKeyShape key →
      ctx.ecdsaSighash code version last.toUInt32 = some digest →
      DigestCall p H lib post (stackRange (sp + 224#64)) base k need fs sp (sp + 224#64 + 48#64) tx
        index (checker + 24#64) (versionWord version) cache (scriptBlocks data cap) data cap code
        last digest.bytes)
    (verify : ∀ body last digest data cap, sig = body ++ [last] → Spend.HasKeyShape key →
      ctx.ecdsaSighash code version last.toUInt32 = some digest →
      VerifyCall p H lib post (stackRange (sp + 224#64)) base k fs sp (scriptBlocks data cap) key
        digest.bytes body (Secp256k1.Ecdsa.verifyEncoded false key body digest.bytes)) :
    CheckerCall p H lib post base k (need + 1) fs (sp + 224#64) vecSig vecKey checker checkRule
      version code (ctx.checkEcdsa sig key code version) := by
  intro u m data cap q call df a7 a6 a2 a1 a8 work script next
  have frame : StackFrame (stackRange (sp + 224#64)) 61440 224 sp :=
    outer.callee rfl (by decide) (by decide) (by decide)
  have room := frame.room ses (by decide)
  have linked := ses.code work
  have link := call.link
  have judged (ok : Bool) (eq : ctx.checkEcdsa sig key code version = ok) :
      Judged p H lib post (stackRange (sp + 224#64)) base u.mem k fs sp (here + 716) q
        (scriptBlocks data cap) ok := by
    intro v site bit keep work
    refine next v site (eq ▸ bit) (keep.parts fun r mem => ⟨_, List.mem_cons_self, ?_⟩) work
    obtain rfl := List.mem_singleton.mp mem
    have := Part.at_ (s := (sp + 224#64 - 65536#64, 65536)) 3872#64 61664 (by norm_num)
    rwa [show (sp + 224#64 - 65536#64, 65536).1 + 3872#64 = sp - BitVec.ofNat 64 61440 by
      change sp + 224#64 - 65536#64 + 3872#64 = sp - 61440#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
  have keyGap : DisjointRead (sp - BitVec.ofNat 64 61440) 61664 vecKey 16 :=
    (keyVec.away.mono frame.inside).reads
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  have top := call.top
  have pc := call.pc
  have tls := call.tls
  have kept := call.kept
  dsimp only at *
  have at_ : sp + 224#64 - 8 = sp + 216#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  rw [at_] at top
  rw [top] at link
  subst tls
  rw [show (checkRule : Word) = checkRule + 0 from (BitVec.add_zero _).symm] at pc
  subst pc
  have trail0 : HeapTrail H [checkRange sp] m0 m0 [] := .start
  obtain ⟨-, u1, path1, pc1, tls1, top1, bp1, c12, c6, c0, c7, c1, c8, keep1, saved1⟩ :=
    checkerPrologue (f := f0) (key := key) linked room top kept ses.tls (frame.guard ses)
      (ses.canary work) link a2 keyVec.read keyGap (keyVec.begin work) (keyVec.finish work)
      (by have := keyVec.small; omega)
  have df1 := path1.direction.trans df
  have own1 : ∀ o ∈ [((152, 8) : Word × Nat), (168, 48)],
      (o.1 + BitVec.ofNat 64 61440).toNat + o.2 ≤ 61664 := by
    simp only [List.forall_mem_cons]
    exact ⟨by decide, by decide, by simp⟩
  have inRange {os : List (Word × Nat)}
      (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 61440).toNat + o.2 ≤ 61664) :
      ∀ r ∈ spots sp os, ∃ q ∈ [checkRange sp] ++ [], Part r q := fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨_, by simp, checkRange_slot o.1 o.2 (fit o own)⟩
  have work1 := frame.changes work keep1 own1
  have trail1 := trail0.changes keep1 (frame.owned work own1) (inRange own1)
  refine .code path1 ?_
  obtain ⟨pc0, r1, f1, m1, fs1⟩ := u1
  dsimp only at *
  subst tls1
  by_cases empty : key = []
  · rw [ite_eq_left empty] at pc1
    subst pc1
    obtain ⟨-, u2, path2, pc2, tls2, mem2, -, bp2, zero2⟩ := checkerZero (r := r1) (f := f1)
      (fs := fs1) (ses.code work1)
    exact .code path2 (finish ses frame (mem2 ▸ work1).fewer (mem2 ▸ trail1) (mem2 ▸ saved1)
      (by decide) pc2 tls2 (bp2.trans bp1) (path2.direction.trans df1) (by rw [zero2]; rfl)
      (judged false (checkEcdsa_shape (by simp [Spend.HasKeyShape, empty]))))
  rw [ite_eq_right empty] at pc1
  subst pc1
  obtain ⟨-, u2, path2, tls2, top2, bp2, res2⟩ := checkerKey (f := f1) (fs := fs1) (key := key)
    (ses.code work1) room top1 bp1 df1 empty c6 c0 keyVec.small keyVec.readData
    (keyVec.awayData.mono frame.inside).reads (keyVec.contents work1)
  have df2 := path2.direction.trans df1
  refine .code path2 ?_
  rcases res2 with ⟨bad, pc2, zero2, mem2⟩ | ⟨shape, pc2, d12, d3, d14, d15, d13, keep2, copy2⟩
  · exact finish ses frame (mem2 ▸ work1).fewer (mem2 ▸ trail1) (mem2 ▸ saved1)
      (by decide) pc2 tls2 bp2 df2 (by rw [zero2]; rfl) (judged false (checkEcdsa_shape bad))
  have own2 : ∀ o ∈ [((80, 65) : Word × Nat)],
      (o.1 + BitVec.ofNat 64 61440).toNat + o.2 ≤ 61664 :=
    List.forall_mem_singleton.mpr (by decide)
  have small : key.length ≤ 65 := by
    by_contra long
    exact Spend.badShape_of_length (by omega) (by omega) shape
  have h2 : CheckMemory H (stackRange (sp + 224#64)) base m0 (scriptBlocks data cap) []
      (k + need + 1) q sp (readLE base (fs1 + 40#64) 8) (here + 716) key u2.mem :=
    ⟨frame.changes work1 keep2 own2,
      trail1.changes keep2 (frame.owned work1 own2) (inRange own2),
      saved1.changes keep2 (lo := 152) (n := 72) (StackBlock.clearSpot sp 152 72 (by decide))
        (by simp [checkSaved]), copy2⟩
  have versions : ((r1 8).truncate 32).zeroExtend 64 = versionWord version := by
    rw [c8, a8]
    rcases ecdsa with rfl | rfl <;> rfl
  have site2 : CallSite sp fs1 (checking sp checker (versionWord version) (sp + 224#64 + 48#64)
      vecSig) (checkRule + 167) u2 := by
    refine ⟨pc2, top2, calleeSaved_all.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, tls2, df2⟩
    · exact d3.trans (c7.trans a7)
    · exact bp2
    · exact d12.trans (c12.trans a6)
    · exact d13.trans versions
    · exact d14.trans (c1.trans a1)
    · exact d15
  have scripts (heap : Memory) (keep : H.Keeps [checkRange sp] m0 heap) :
      HeapScript heap (sp + 224#64 + 48#64) data cap code := by
    refine script_keeps work script (outer.slot 48 32 (by decide)) (fun _ mem => mem) keep
      (fun r mem => ?_) fun r mem b own => ?_
    · obtain rfl := List.mem_singleton.mp mem
      refine apart_under (a := sp - BitVec.ofNat 64 61440) (k := 61664) ?_ (by decide) (by decide)
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)
    · obtain rfl := List.mem_singleton.mp mem
      exact ((work.away b own).mono_right frame.inside).symm
  refine copySig ses frame h2 small sigVec sigSmall object site2
    (fun none v pc3 tls3 bp3 zero3 df3 h3 => ?_)
    fun body last a split v slot site3 eight h3 vec3 => ?_
  · subst none
    exact finish ses frame (h3.work.fewer (n := need + 1)) h3.trail h3.saved (by decide) pc3 tls3
      bp3 df3 (by rw [zero3]; rfl) (judged false rfl)
  · obtain ⟨digest, sighash⟩ : ∃ digest,
        ctx.ecdsaSighash code version last.toUInt32 = some digest := by
      rcases ecdsa with rfl | rfl <;> exact ⟨_, rfl⟩
    have short : body.length < 520 := by
      rw [split, List.length_append] at sigSmall
      simpa using sigSmall
    exact judge ses frame h3 vec3 small short object site3 eight (by decide) scripts
      (hash body last digest data cap split shape sighash)
      (verify body last digest data cap split shape sighash)
      (judged _ (by rw [split]; exact checkEcdsa_snoc sighash))

end BtcLean.Impl.ISA.X86.CheckSig
