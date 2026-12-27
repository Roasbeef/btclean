import BtcLean.Impl.ISA.RV64.CoreCheckerCall
import BtcLean.Impl.ISA.RV64.CoreCheckerEntry
import BtcLean.Impl.ISA.RV64.CoreCheckerVerdict
import BtcLean.Impl.ISA.ScriptStays
import BtcLean.Impl.ISA.Spend.CheckEcdsa

/-!
  # RV64 CheckECDSASignature for any script code

  The function meets the condition that EvalChecksig places on its virtual
  checker call.

  Checked claims:
  * The answer is the reference ECDSA check for every key and signature.
  * A key without a known form and an empty signature need no digest.
  * The digest function is a stated condition.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SigVersion CheckContext)
open BtcLean.Secp256k1
open Core.SecpParse

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat} {base : Memory}
  {cell sp back object vecSig ptrSig vecKey ptrKey checker table tx index cache : Word}
  {k need : Nat} {post : State → Prop} {version : SigVersion} {sig key code : List UInt8}
  {ctx : CheckContext} {encode : Point → Vector UInt8 64} {sign : Nat → Nat → Vector UInt8 64}

/-- CheckECDSASignature meets the condition of EvalChecksig. Its body has
the stack pointer `sp`. -/
theorem checkerCall (ses : Session p H lib S base cell) (held : SecpHeld p H S base)
    (cover : lib.Covers (secpLibrary p encode sign)) (faithful : Faithful encode sign)
    (outer : StackFrame S 65536 size (sp + 224#64)) (even : back.toNat % 2 = 0)
    (inS : Part (object, 32) S) (above : Apart (checkRange sp) (object, 32))
    (sigVec : Operand p H S base vecSig ptrSig sig) (sigSmall : sig.length ≤ 520)
    (keyVec : Operand p H S base vecKey ptrKey key)
    (checks : CheckerObject p H S base checker table tx index cache)
    (kind : EcdsaClass p H lib S base checker table ctx.cache)
    (ecdsa : version = .base ∨ version = .witnessV0)
    (hash : ∀ body last digest data cap, sig = body ++ [last] → Spend.HasKeyShape key →
      ctx.ecdsaSighash code version last.toUInt32 = some digest →
      DigestCall p H lib post S base k need sp object tx index (checker + 24#64)
        (versionWord version) cache (scriptBlocks data cap) data cap code last digest.bytes) :
    CheckerCall p H lib post S base k (need + 1) (sp + 224#64) back object vecSig vecKey checker
      checkRule version code (ctx.checkEcdsa sig key code version) := by
  intro u m data cap q call a0 a1 a2 a3 a4 work script next
  have frame : StackFrame S 61440 224 sp :=
    outer.callee rfl (by decide) (by decide) (by decide)
  have judged (ok : Bool) (eq : ctx.checkEcdsa sig key code version = ok) :
      Judged p H lib post S base u.mem k sp back q (scriptBlocks data cap) ok := by
    intro v site bit keep work
    refine next v site (eq ▸ bit) (keep.parts fun r mem => ⟨_, List.mem_cons_self, ?_⟩) work
    obtain rfl := List.mem_singleton.mp mem
    have := Part.at_ (s := (sp + 224#64 - 65536#64, 65536)) 3872#64 61664 (by norm_num)
    rwa [show (sp + 224#64 - 65536#64, 65536).1 + 3872#64 = sp - BitVec.ofNat 64 61440 by
      change sp + 224#64 - 65536#64 + 3872#64 = sp - 61440#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
  refine takeKey (m0 := u.mem) ses frame even keyVec ⟨call.pc, rfl, call.link, call.top,
    call.kept⟩ work a0 a1 a2
    a3 a4 (fun bad => ?_) fun shape v pc4 hold4 nine4 h4 => ?_
  · exact fun v site bit keep work =>
      judged false (Spend.checkEcdsa_shape bad) v site bit keep work.fewer
  refine copySig ses frame (k := k + need) h4 (keyShort shape) sigVec sigSmall pc4 hold4 nine4
    (fun none v pc5 zero5 top5 cell5 kept5 h5 => ?_)
    fun body last a split5 v pc5 hold5 full5 h5 => ?_
  · subst none
    exact checkerDone ses frame (h5.work.fewer (n := need + 1)) h5.trail h5.saved even pc5 top5
      cell5 kept5 (zero5.trans rfl) (judged false rfl)
  · obtain ⟨digest, sighash⟩ : ∃ digest,
        ctx.ecdsaSighash code version last.toUInt32 = some digest := by
      rcases ecdsa with rfl | rfl <;> exact ⟨_, rfl⟩
    have short : body.length < 520 := by
      rw [split5, List.length_append] at sigSmall
      simpa using sigSmall
    exact judge ses held cover faithful frame h5 shape (by omega) checks kind pc5 hold5 full5 even
      (fun heap keep => script_keeps work script inS (fun _ mem => mem) keep
        (fun r mem => List.mem_singleton.mp mem ▸ above) fun r mem b own =>
          List.mem_singleton.mp mem ▸ ((work.away b own).mono_right frame.inside).symm)
      (hash body last digest data cap split5 shape sighash)
      (judged _ (by
        rw [split5, Spend.checkEcdsa_snoc shape sighash]))

end BtcLean.Impl.ISA.RV64.CoreSpend
