import BtcLean.Impl.ISA.X86.VerifyUnlockParserResume
import BtcLean.Impl.ISA.X86.EvalPubKeyLeave

/-!
  # The checked x86-64 zero result reaches the checker

  A false result from the key parser or the lax DER parser selects
  the same epilogue. In either case the verifier's own machine code
  clears EAX, checks the guard and returns to the checker.

  Checked claims:
  * The actual RET resumes at checker +432 with zero in RAX.
  * An unsuccessful SEC1 parse suffices for this return on every
    permitted reply, with all caller data above the stack intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

variable {deep : Bool}

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

open Eval.LegacyHash (AtChoice destination)
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

variable {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {method : UInt8} {d : State}

open BtcLean.Secp256k1 (Point)
open BtcLean.Impl.ISA.Core.SecpParse
open Eval.PubKey

variable {y a b c k : State} {encode : Point → Vector UInt8 64}

/-- A failed public key verification resumes in the checker with its
nonvolatile registers, caller data and a concrete zero result. -/
structure VerifyFailed (y z : State) : Prop where
  /-- Only the result register and volatile registers can reflect parser data. -/
  result : z.regs 0 = 0
  /-- The caller resumes after its direct call with its stack balanced. -/
  site : z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP
  /-- The caller's six nonvolatile registers retain their original values. -/
  kept : z.regs 3 = y.regs 3 ∧ z.regs 5 = y.regs 5 ∧ z.regs 12 = y.regs 12 ∧
    z.regs 13 = y.regs 13 ∧ z.regs 14 = y.regs 14 ∧ z.regs 15 = y.regs 15
  /-- The thread base and direction agree with the checker. -/
  thread : z.fsBase = 0x6000 ∧ z.directionFlag = false
  /-- The caller's own frame is outside the verifier's possible writes. -/
  frame : Scan.Framed y.mem z.mem 0x27000 1024

/-- At either test a zero parser result selects the checked epilogue
which restores the verifier's caller and returns zero. -/
theorem AtParserTest.failed [supplied : Core.CallerMemory (BitVec 64)] {off : Word}
    (h : AtParserTest y b off) (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (which : off = 138 ∨ off = 165) (result : (b.regs 0).truncate 32 = 0) :
    Returns permissions b (VerifyFailed y) := by
  obtain ⟨code, ex⟩ := ((source.afterVerifier h.frame).parsers size).verify
  have test : CheckedArrives permissions b (fun c =>
      c.pc = coreAMD64PubKeyVerifyBase + 67 ∧ c.regs = b.regs ∧
      c.mem = b.mem ∧ c.fsBase = b.fsBase) := by
    rcases which with rfl | rfl
    · have path := failedKey (f := b.flags) (fs := b.fsBase) code ex result
      rw [← h.pc] at path
      exact path
    have path := failedDer (f := b.flags) (fs := b.fsBase) code ex result
    rw [← h.pc] at path
    exact path
  obtain ⟨_, c, path, pc, regs, mem, tls⟩ := test
  obtain ⟨guard, bx, bp, saved, link⟩ := h.saved
  have ret := Eval.PubKey.leave (f := c.flags) (r := b.regs) (fs := b.fsBase)
    code ex h.stack (readable (by decide))
    (by rw [h.thread.1]; exact readable (by decide))
    (by rw [h.thread.1]; exact guard) (by rw [link]; decide)
  have same : (⟨coreAMD64PubKeyVerifyBase + 67, b.regs, c.flags, b.mem, b.fsBase⟩ : State) = c :=
    by rw [← pc, ← regs, ← mem, ← tls]
  rw [same] at ret
  obtain ⟨before, z, finished, decode, step, site, heap, fs, top, zero, r3, r5, r12,
      r13, r14, r15, _⟩ := ret
  have trace : CheckedTrace permissions b before := path.trans finished
  refine ⟨before, z, trace, decode, step, zero, ⟨site.trans link, top⟩,
    ⟨r3.trans bx, r5.trans bp, r12.trans saved, r13.trans h.kept.1,
      r14.trans h.kept.2.1, r15.trans h.kept.2.2⟩,
    ⟨fs.trans h.thread.1, (CheckedTrace.direction (trace.tail step)).trans h.thread.2⟩, ?_⟩
  rw [heap]
  exact h.frame

/-- A failed public key parse returns to the actual checker for every
admitted reply, without entering the DER routine. -/
theorem AtPublicParser.failed [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtPublicParser key y k) (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (reply : PublicReply encode k b) (bad : Spend.keyParses key = false) :
    Returns permissions b (VerifyFailed y) := by
  obtain ⟨test, _, result⟩ := h.resume reply
  apply test.failed source size (.inl rfl)
  rw [result, keyCode, bad]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
