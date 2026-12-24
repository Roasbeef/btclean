import BtcLean.Impl.ISA.X86.VerifyUnlockSecpImages
import BtcLean.Impl.ISA.X86.VerifyUnlockDerParsed

/-!
  # The two x86-64 service calls after a successful DER parse

  Both calls push a link just below the key. The same signature object
  stays in RSI and the same callee-saved registers remain live across
  the calls. Normalization alone may change that object in place.

  Checked claims:
  * The stack, saved words, relocated context and signature span are valid.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


/-- The call reaches the given linked service, its caller retains
the verifier's saved words and its two local objects are readable. -/
structure SecpCall (y a s : State) (site off : Word) (image : Array (BitVec 8)) : Prop where
  /-- The existing caller performed the linked call. -/
  path : CheckedTrace permissions a s
  /-- The pinned entry is reached and executable. -/
  text : s.pc = site ∧ Mapped site image s.mem ∧ UserSpan permissions.executable site image.size
  /-- The context includes the relocated callback fields. -/
  context : s.regs 7 = coreAMD64SecpContextBase ∧
    Mapped coreAMD64SecpContextBase coreAMD64SecpContextLoaded s.mem ∧
    UserSpan permissions.readable coreAMD64SecpContextBase coreAMD64SecpContextLoaded.size
  /-- The stack is aligned with a readable user return address. -/
  link : s.regs 4 = verifySP - 8 ∧ (s.regs 4).toNat % 16 = 8 ∧
    readLE s.mem (s.regs 4) 8 = coreAMD64PubKeyVerifyBase + off ∧
    UserSpan permissions.readable (s.regs 4) 8 ∧ (coreAMD64PubKeyVerifyBase + off).toNat < 2 ^ 47
  /-- Scratch below the link is writable. -/
  scratch : 0x27000 ≤ (s.regs 4).toNat ∧
    UserSpan permissions.writable 0x27000 ((s.regs 4).toNat - 0x27000)
  /-- RSI points to the signature object following the parsed key. -/
  object : s.regs 6 = verifySP + 64 ∧ UserSpan permissions.readable (s.regs 6) 64
  /-- The verifier's three pointers and the checker's three registers survive. -/
  kept : s.regs 3 = verifySP + 64 ∧ s.regs 5 = y.regs 12 ∧ s.regs 12 = verifySP ∧
    s.regs 13 = y.regs 13 ∧ s.regs 14 = y.regs 14 ∧ s.regs 15 = y.regs 15
  /-- The thread base is fixed and the direction flag is clear. -/
  thread : s.fsBase = 0x6000 ∧ s.directionFlag = false
  /-- Only the call's link below the key can change. -/
  push : Scan.Framed a.mem s.mem 0x27000 848
  /-- The verifier still has the checker's registers, guard and link. -/
  saved : VerifySaved y s.mem
  /-- The original checker frame is untouched. -/
  frame : Scan.Framed y.mem s.mem 0x27000 1024

/-- The call itself leaves both 64-byte locals intact. -/
theorem SecpCall.objects {site off : Word} {image : Array (BitVec 8)}
    (h : SecpCall y a s site off image) :
    ShaReply.argument s.mem verifySP 64 = ShaReply.argument a.mem verifySP 64 ∧
    ShaReply.argument s.mem (s.regs 6) 64 = ShaReply.argument a.mem (verifySP + 64) 64 := by
  rw [h.object.1]
  refine ⟨belowKey h.push (by decide), sameArgument fun _ gap => h.push.byte ?_ gap⟩
  exact separate (by decide) (by decide) (by decide)

/-- Given the concrete entry and register effects of either call, the
original checker source supplies all the remaining ABI obligations. -/
theorem AtParserTest.secpCall [supplied : Core.CallerMemory (BitVec 64)]
    {before site off : Word} {image : Array (BitVec 8)}
    (h : AtParserTest y a before) (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (linked : Source hash s.mem deep →
      Mapped site image s.mem ∧ UserSpan permissions.executable site image.size)
    (safe : (coreAMD64PubKeyVerifyBase + off).toNat < 2 ^ 47)
    (path : CheckedTrace permissions a s) (pc : s.pc = site) (fs : s.fsBase = a.fsBase)
    (mem : s.mem = storeLE 8 a.mem (a.regs 4 - 8) (coreAMD64PubKeyVerifyBase + off))
    (top : s.regs 4 = a.regs 4 - 8) (ctx : s.regs 7 = coreAMD64SecpContextBase)
    (obj : s.regs 6 = verifySP + 64) (bx : s.regs 3 = verifySP + 64)
    (bp : s.regs 5 = y.regs 12) (r12 : s.regs 12 = verifySP)
    (r13 : s.regs 13 = a.regs 13) (r14 : s.regs 14 = a.regs 14)
    (r15 : s.regs 15 = a.regs 15) :
    SecpCall y a s site off image := by
  rw [h.stack] at top mem
  have low : Scan.Framed a.mem s.mem 0x27000 848 := by
    rw [mem]
    exact fun _ _ clear => (clear.storeField 840 8 (by decide)).read_store _ _
  have narrow : Scan.Framed a.mem s.mem 0x27000 984 :=
    fun _ _ clear => low _ _ (fun j hj => (by decide : 848 ≤ 984).trans (clear j hj))
  have frame := nestedFrame h.frame narrow
  have after := source.afterVerifier frame
  refine ⟨path, ⟨pc, linked after⟩, ⟨ctx, (after.parsers size).context⟩, ?_, ?_, ?_,
    ⟨bx, bp, r12, r13.trans h.kept.1, r14.trans h.kept.2.1, r15.trans h.kept.2.2⟩,
    ⟨fs.trans h.thread.1, path.direction.trans h.thread.2⟩, low, h.saved.after narrow, frame⟩
  · rw [top, mem]
    exact ⟨rfl, by decide, Scan.read_eight .., readable (by decide), safe⟩
  · rw [top]
    exact ⟨by decide, writable (by decide) (by decide)⟩
  rw [obj]
  exact ⟨rfl, readable (by decide)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
