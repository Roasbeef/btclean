import BtcLean.Impl.ISA.X86.VerifyUnlockParserPublic

/-!
  # The verifier resumes after the x86-64 public key parser

  The ABI allows arbitrary volatile registers and scratch. The next
  branch uses EAX, the signature vector in RBX, the stack pointer
  and the registers and slots needed to return to the checker.

  Checked claims:
  * Every admitted parser reply restores the verifier at +138.
  * The exact low word is determined by the SEC1 input.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

/-- A parser has returned to a linked verifier test. The words needed
for the epilogue and the checker's higher frame are still available. -/
structure AtParserTest (y b : State) (off : Word) : Prop where
  /-- The instruction pointer names the specified verifier block. -/
  pc : b.pc = coreAMD64PubKeyVerifyBase + off
  /-- The parser has consumed its return address. -/
  stack : b.regs 4 = verifySP
  /-- The remaining three nonvolatile registers still belong to the checker. -/
  kept : b.regs 13 = y.regs 13 ∧ b.regs 14 = y.regs 14 ∧ b.regs 15 = y.regs 15
  /-- The thread context and direction are ready for another call. -/
  thread : b.fsBase = 0x6000 ∧ b.directionFlag = false
  /-- The saved guard, three registers and link remain readable. -/
  saved : VerifySaved y b.mem
  /-- The caller frame and both operand copies remain undisturbed. -/
  frame : Scan.Framed y.mem b.mem 0x27000 1024

/-- A nested call can change its own stack without compromising the
unchanged frame above the verifier's five saved words. -/
theorem nestedFrame (outer : Scan.Framed m heap 0x27000 1024)
    {next : Memory} (inner : Scan.Framed heap next 0x27000 984) :
    Scan.Framed m next 0x27000 1024 := fun _ _ gap =>
  (inner _ _ (fun j hj => (by decide : 984 ≤ 1024).trans (gap j hj))).trans (outer _ _ gap)

/-- For every parser reply the original key determines EAX at +138.
The signature vector and all saved registers are available there. -/
theorem AtPublicParser.resume (h : AtPublicParser key y k) (reply : PublicReply encode k b) :
    AtParserTest y b 138 ∧ b.regs 3 = y.regs 13 ∧
    (b.regs 0).truncate 32 = BitVec.ofNat 32 (keyCode key) := by
  have result := h.request.code h.bound reply
  obtain ⟨code, output, _, post⟩ := reply
  have frame := h.request.frame post
  obtain ⟨vec, _, u13, u14, u15, thread⟩ := h.live
  obtain ⟨bx, _, _, r13, r14, r15⟩ := post.kept
  refine ⟨⟨post.link.1.trans h.request.1.saved.1, ?_,
    ⟨r13.trans u13, r14.trans u14, r15.trans u15⟩,
    ⟨post.thread.1.trans thread, post.thread.2⟩, h.saved.after frame, nestedFrame h.frame frame⟩,
    bx.trans vec, result⟩
  rw [post.link.2, h.request.2.1]
  rfl

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
