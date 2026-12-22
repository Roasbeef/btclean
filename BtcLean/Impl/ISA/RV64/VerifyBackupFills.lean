import BtcLean.Impl.ISA.RV64.VerifyBackupCopied

/-!
  # Preparing the second RV64 interpreter call with a saved stack

  The verifier only writes the fill buffers and its working fields.
  Both vector headers and every saved allocation remain visible
  after these two measured calls.

  Checked claims:
  * The saved stack keeps the original bytes and allocation rights.
  * The linked call arguments and the spilled P2SH selector survive both fills.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}

open StackItems

variable {left right : List UInt8}

private theorem lower (span : Span live a n) : Span below a n :=
  span.mono (fun _ h => lt_of_lt_of_le h (by decide : 0x4000000 ≤ backup.toNat))

/-- The two verifier fills preserve the saved header, occupied
slots and the exact signature and key bytes. -/
theorem BackupStack.written (stack : BackupStack m left right)
    (change : Written (registers flags) sp 0xc0ffee m heap) :
    BackupStack heap left right := by
  have frame : Span below sp 720 := lower (kept (by decide))
  have inside : Span below (child sp) 1744 := lower (kept (by decide))
  have err : Span below (registers flags 15) 4 := lower (kept (a := 0x4000) (n := 4) (by decide))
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

/-- The loaded verifier and fill stub are available in every
memory preserving the original protected caller reads. -/
theorem fillContext (small : pk.length ≤ 10000)
    (keep : ∀ a k, Protected live sp low (registers flags 15) a k →
      readLE m a k = readLE (memory sig pk) a k) :
    Context permissions m 0 sp (registers flags 15) fill := by
  have ctx := (loaded (sig := sig) small).context frames
  exact ctx.protectedReads body stub
    ⟨kept (by decide), away (by decide), outside (by decide)⟩ keep

/-- The two linked fills after an installed pair lead to the second
EvalScript call with the original witness and the set bit. -/
theorem CopiedPair.fills (h : CopiedPair flags sig pk ptr address left right s)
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
