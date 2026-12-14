import BtcLean.Impl.ISA.X86.VerifyUnlockSequence
import BtcLean.Impl.ISA.X86.VerifySplitPath
import BtcLean.Impl.ISA.X86.VerifyStackView

/-!
  # Passing a scriptSig stack to scriptPubKey on x86-64

  The caller only writes its own frame between the two invocations.
  All allocations remain live even when the unlocking vector has
  spare capacity.

  Checked claims:
  * Every occupied slot and its bytes survive the second call setup.
  * The locking invocation receives the original stack and script.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs canary move fresh ptr buf data stop ret array address : Word}
  {live remaining : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8}

variable {src endSig : Word} {op : UInt8} {tail program : List UInt8}
  {tokens : List Script.Token} {items : StackItems.Items} {count : Nat}

/-- A stack remains represented after writes confined to live caller
regions, provided its outer header also retains the three bounds. -/
theorem MainStack.after {out : Memory} (h : MainStack p live m sp array count items)
    (header : Output.Header out (sp + 1984#64) array (stackEnd array items)
      (array + word (24 * count)))
    (keep : ∀ a j, (∀ b k, Span live b k → DisjointRead b k a j) →
      readLE out a j = readLE m a j) :
    MainStack p live out sp array count items := by
  refine ⟨h.nonempty, h.fits, header, h.storage.1.after (StackItems.headersOfReads ?_)
    (h.storage.2.1.protectedReads (fun _ _ _ => keep _ _)), h.storage.2⟩
  intro i j bound
  have room := bound.trans (Nat.mul_le_mul_left 24 h.fits)
  exact keep _ _ fun _ _ span => (h.apart span).field i j room

/-- The first invocation's RET resumes VerifyScript with the ordered
stack. With flags clear, the next CALL passes it to the locking
interpreter, preserving the empty backup, code and protected reads. -/
theorem UnlockedSequence.pass
    (h : UnlockedSequence p live response bias move sp low fs canary src endSig
      r f m program array count items t)
    (nonempty : items ≠ [])
    (ctx : Context p m bias sp fs (r 9) canary) (off : r 1 = 0)
    (res : Zero p live remaining m bias sp low fs canary r) :
    let base := bias + coreAMD64VerifyScriptBase
    CheckedArrives p t (fun u =>
      EvalCall base sp fs r 523 (r 6) 2304 u ∧ Unlocked live base sp low fs canary r m u ∧
      (readLE u.mem (sp + 1896#64) 4).truncate 32 = 0 ∧
      Output.Header u.mem (sp + 2016) 0 0 0 ∧ MainStack p live u.mem sp array count items ∧
      LockFrame p live low sp (r 9) m u.mem) := by
  obtain ⟨s, _, _, first, start, _, _, _, _, pc, tls, abi, yes, header, fit, stored,
    effects, mapped⟩ := h
  obtain ⟨unlocked, top, bp, backup⟩ :=
    start.afterEffects tls abi effects ctx.status res.copy.depth res.frame
  have liveText : Span live (bias + coreAMD64VerifyScriptBase) part.size := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (res.text.2.2.mono res.subset).field 0 part.size (by decide +kernel)
  have text := mapped (Eval.preserve first ctx.text ctx.exec) ctx.exec liveText
  rw [start.1.2.2.2.2.2.1] at header
  obtain ⟨ok, u, run, call, frame, bit, nil, kept, writes⟩ :=
    unlocked.passHeaders ctx off pc yes top bp header backup text
  have before : MainStack p live t.mem sp array count items := ⟨nonempty, fit, header, stored⟩
  have caller : Span live sp 2568 := by simpa using res.frame.field 0 2568 (by decide)
  exact ⟨ok, u, run, call, frame, bit, nil, before.after kept (fun _ _ gap =>
    writes _ _ (gap _ _ caller)), frame.2.2.2.2.2.2, fun image ex span =>
      Eval.preserve run (mapped (Eval.preserve first image ex) ex span) ex⟩

end BtcLean.Impl.ISA.X86.Verify
