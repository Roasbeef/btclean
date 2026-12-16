import BtcLean.Impl.ISA.X86.VerifyUnlockDerCompact

/-!
  # Returning an empty DER rejection to the x86-64 verifier

  The compact routine reports successful initialization. The caller
  explicitly ignores that code, clears EAX and tests the saved original
  signature length. A zero length therefore returns failure.

  Checked claims:
  * Every accepted initialization response with a zero signature
    length leads through the guard and RET to verifier +165.
  * The DER parser restores all four saved registers and returns zero.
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

variable {e q w out : State}

/-- A checked DER return resumes the verifier's second parser test
with zero in the result register and all saved words available. -/
structure DerRejected (y e q out : State) : Prop where
  /-- The suffix starting at the compact reply executes through RET. -/
  path : Returns permissions q (· = out)
  /-- The DER parser returns zero. -/
  result : out.regs 0 = 0
  /-- All four DER callee saves are restored from the stack. -/
  restored : out.regs 3 = e.regs 3 ∧ out.regs 5 = e.regs 5 ∧
    out.regs 12 = e.regs 12 ∧ out.regs 13 = e.regs 13
  /-- The verifier can test the returned value at the actual link. -/
  test : AtParserTest y out 165

/-- With an empty shortened signature, every admitted compact reply
leads to a checked zero return to the public key verifier. -/
theorem AtCompact.rejectEmpty [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtCompact e w) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep)
    (size : hash.length = 20)
    (empty : signature.dropLast = []) (reply : CompactReply w q) :
    ∃ out, DerRejected y e q out := by
  have post := reply.zeroes
  have frame := h.request.frame reply
  have kept := nestedFrame (nestedFrame entry.frame h.frame) frame
  obtain ⟨mapped, ex⟩ := ((source.afterVerifier kept).parsers size).der
  obtain ⟨guard, bx, bp, r12, r13, link⟩ := h.saved.afterReply h.request reply
  have pc := post.link.1.trans h.request.1.saved.1
  have seg := post.thread.1.trans h.thread
  have top : q.regs 4 = derSP := by rw [post.link.2, h.request.2.1]; rfl
  have length : q.regs 3 = 0 := by
    rw [post.kept.1, h.length, entry.args.2.2, empty]
    rfl
  have suffix := leaveEmpty (f := q.flags) (fs := q.fsBase) mapped ex top length
    (readable (by decide)) (by rw [seg]; exact readable (by decide))
    (by rw [seg]; exact guard) (by rw [link]; decide)
  rw [← pc] at suffix
  obtain ⟨before, out, ran, decode, step, site, mem, fs, stack, result, old3, old5,
    old12, old13, old14, old15⟩ := suffix
  have trace : CheckedTrace permissions q out := ran.tail step
  obtain ⟨_, _, _, _, saved14, saved15⟩ := post.kept
  refine ⟨out, ⟨before, out, ran, decode, step, rfl⟩, result,
    ⟨old3.trans bx, old5.trans bp, old12.trans r12, old13.trans r13⟩,
    site.trans link, stack,
    ⟨(old13.trans r13).trans entry.kept.1,
      ((old14.trans saved14).trans h.kept.1).trans entry.kept.2.1,
      ((old15.trans saved15).trans h.kept.2).trans entry.kept.2.2⟩,
    ⟨fs.trans seg, trace.direction.trans post.thread.2⟩, ?_, ?_⟩
  · rw [mem]
    exact (entry.saved.after h.frame).after frame
  rw [mem]
  exact kept

/-- The verifier checks the actual DER return and itself returns zero
to the checker at +432. -/
theorem DerRejected.failed [supplied : Core.CallerMemory (BitVec 64)]
    (h : DerRejected y e q out) (source : Source hash y.mem deep)
    (size : hash.length = 20) :
    Returns permissions out (VerifyFailed y) :=
  h.test.failed source size (.inr rfl) (by rw [h.result]; rfl)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
