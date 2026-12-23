import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCopy
import BtcLean.Impl.ISA.RV64.VerifyNullFills

/-!
  # Setting up the RV64 locking call after a saved empty key

  Checked claims:
  * The two checked fill calls preserve both saved slots.
  * The verifier passes the original witness selection and flag word.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {m heap : Memory} {s t : State} {a : Word} {n : Nat}
open VerifySequenceFixture (live kept outside)
open VerifyWitness (fill)
open BtcLean.Script (Flags)
variable {sig pk : List UInt8} {flags : Flags} {signature : Script.Token}
open StackItems
variable {right : List UInt8}

private theorem beforeZeroKeyBackup (span : Span live a n) : Span below a n :=
  span.mono (fun _ h => lt_of_lt_of_le h (by decide : 0x4000000 ≤ backup.toNat))

/-- The two verifier fills preserve the saved header, occupied
slots and the exact signature bytes and null key. -/
theorem ZeroKeyBackup.written (stack : ZeroKeyBackup m right)
    (change : Written (registers flags) sp 0xc0ffee m heap) :
    ZeroKeyBackup heap right := by
  have frame : Span below sp 720 := beforeZeroKeyBackup (kept (by decide))
  have inside : Span below (child sp) 1744 := beforeZeroKeyBackup (kept (by decide))
  have err : Span below (registers flags 15) 4 :=
    beforeZeroKeyBackup (kept (a := 0x4000) (n := 4) (by decide))
  have outside : ∀ a n, (∀ b k, Span below b k → DisjointRead b k a n) →
      readLE heap a n = readLE m a n :=
    fun a n gap => change.1 a n ⟨gap _ _ frame, gap _ _ inside, fun _ => gap _ _ err⟩
  refine { stack with
    header := ?_
    entries := stack.entries.after (headersOfReads ?_)
      (stack.owned.protectedReads fun a n _ gap => outside a n gap) }
  · have keptWords := change.2.1
    have installed := stack.header
    simp only [Output.Header, BitVec.add_assoc] at installed ⊢
    unfold Keeps at keptWords
    simpa (disch := decide) only [keptWords] using installed
  · intro i k fit
    exact outside _ _ fun _ _ span => ((stack.slots.apart (prior _ span)).flip).field i k fit

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two linked fills after an installed pair lead to the second
EvalScript call with the original witness and the set bit. -/
theorem ZeroKeyCopied.fills (h : ZeroKeyCopied flags sig pk signature s)
    (small : pk.length ≤ 10000) :
    ∃ t, Memset.Via permissions fill respond [sp + 345, sp + 386] s t ∧
      EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
        (registers flags 11) 344 t ∧
      t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12) ∧
      readLE t.mem (sp + 8) 8 = 1 ∧ Written (registers flags) sp 0xc0ffee s.mem t.mem := by
  have ctx := fillContext (flags := flags) small h.keep
  have gap : DisjointRead sp 600 (0 + coreRV64VerifyScriptBase) part.size :=
    fun i hi => le_trans (by decide : 600 ≤ 720) (ctx.safe.1 i hi)
  obtain ⟨u, path, req, main, w1, b1, prior, words, saved⟩ :=
    requestPk ctx.text gap ctx.write ctx.words h.args h.saved h.main ctx.exec
  have start : CheckedTrace permissions s u := by
    have pc : s.pc = 0 + coreRV64VerifyScriptBase + 254 := h.pc
    rw [← pc] at path
    exact path
  obtain ⟨t, tail, next, w2, b2, post, header, regs⟩ :=
    preparePkKeeping (ctx.after prior) VerifySequencePool.fills req main saved
  exact ⟨t, Memset.Via.prepend start tail, next, w2.trans (w1.trans h.witness),
    b2.trans (b1.trans h.bit), prior.trans post, words.trans header, regs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
