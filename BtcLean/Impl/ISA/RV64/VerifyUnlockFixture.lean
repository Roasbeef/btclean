import BtcLean.Impl.ISA.RV64.VerifyUnlockDup
import BtcLean.Impl.ISA.RV64.VerifySplitFixture
import BtcLean.Impl.ISA.RV64.VerifyDupTableFixture

/-!
  # The RV64 Core caller at a leading OP_DUP

  The two script objects have separate backing storage. The same
  verifier frame and allocation service carry the unlocking stack
  through to the first operation of the locking script.

  Checked claims:
  * The signature inputs belong to the second interpreter invocation.
  * The dispatch table stays mapped for any represented locking script.
  * For pushes fitting on the unlocking page and within the stack
    limit, the interpreter reaches OP_DUP with the entire stack and
    the exact unread suffix of the locking script.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open BtcLean.Impl.Btcd.RiscV (Word readLE State)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (imageIndex regs live frames range kept bounded)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The locking program can change without moving the OP_DUP table
or its protected reader interval. -/
theorem dispatch {sig pk : List UInt8} (small : pk.length ≤ 10000) :
    DupTable permissions live (memory sig pk) 0 sp low (regs 15) := by
  have installed : Btcd.RiscV.Text.Mapped coreRV64EvalDispatchBase coreRV64EvalDispatch
      (VerifySequenceFixture.memory pk) :=
    EngineWitness.Segment.mappedWith (i := imageIndex coreRV64EvalDispatchBase)
      (VerifySequenceFixture.ordered small) rfl
  exact ⟨(Core.SplitScript.frame _ sig).mapped (Core.SplitScript.apart (by decide +kernel))
    installed, (dupTable (sig := sig)).2⟩

/-- The execution starts at VerifyScript and reaches the first
locking handler. The caller retains the unlocking stack, the
protected reads and the checked trace up to the handler. -/
def DupPrefix (sig rest : List UInt8) (tokens : List Script.Token)
    (items : Core.StackItems.Items) (array : Word) (v : State) : Prop :=
  let m := memory sig (118 :: rest)
  let stop := 0x10000 + word (118 :: rest).length
  ∃ s t u capacity,
    Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, regs, m⟩ s ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 224 (regs 10) 216 s ∧
    SequencePushed permissions live respond 0 0x5300 sp array capacity items tokens s t ∧
    (∀ flags checker, Script.eval flags .base checker 0 sig [] =
      .ok (items.map Prod.snd).reverse) ∧
    Memset.Via permissions fill respond [sp + 345, sp + 386] t u ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 regs 328 (regs 11) 344 u ∧
    u.regs 18 = selectedWitness coreRV64VerifyScriptBase (regs 12) ∧
    readLE u.mem (sp + 8) 8 = 0 ∧ EmptyCopy u.mem sp ∧ Saved u.mem sp 0xc0ffee regs ∧
    MainStack permissions live u.mem sp array capacity items ∧
    (∀ a k, Protected live sp low (regs 15) a k → readLE u.mem a k = readLE m a k) ∧
    CheckedTrace permissions u v ∧
    Eval.Dup.Prefix permissions u.mem u.regs coreRV64EvalScriptBase (child sp)
      0x6028 0xc0ffee 0x10000 stop v ∧
    Eval.Payload.Sequence.Inherited permissions live v.mem u.regs items array capacity ∧
    Core.ScriptRange v.mem (0x10000 + 1) stop rest ∧
    Eval.SigInputs u.regs (child sp) 0x10000 v

/-- A nonempty scriptSig of pushes fitting on the page reaches
the locking OP_DUP with the original payloads in program order and
the saved inputs of the locking interpreter. -/
theorem reachDupPrefix {input : TxIn} {op : UInt8} {tail rest : List UInt8}
    {tokens : List Script.Token}
    (sig : input.scriptSig.code.val = op :: tail)
    (seq : Spend.PushSequence (op :: tail) tokens)
    (size : (op :: tail).length ≤ 3840) (limit : tokens.length ≤ 1000)
    (small : ((118 : UInt8) :: rest).length ≤ 10000) :
    ∃ items array v, DupPrefix (op :: tail) rest tokens items array v ∧
      items.map Prod.snd = tokens.map Script.Token.data := by
  obtain ⟨_, sigRead, sigSpan⟩ := sigRangeInPage size
  obtain ⟨apart, _, held⟩ := range small
  have zero := copy (sig := op :: tail) small
  have suf := suffix (sig := op :: tail) small []
  have leg := legacy (sig := op :: tail) small
  obtain ⟨s, t, u, array, capacity, items, entry, start, run, eval, path, call, chosen,
      mask, backup, saved, view, keep⟩ :=
    Verify.reachUnlockSequence sig seq (size.trans (by decide)) limit
      (loaded small) frames (environment small) VerifySequencePool.fills (ready small)
      rfl (by decide) (by decide) (by rw [sig]; exact unlockingInPage small size) rfl
      (kept (by decide)) (away (by decide)) sigRead sigSpan (kept (by decide +kernel))
      (kept (by decide +kernel)) zero (tables small) (fun _ _ => library small _)
      body stub leg.slot (by decide)
      (fun _ _ _ => VerifySequencePool.runtime bounded _ _ seq (by omega))
  obtain ⟨v, trace, ⟨state, args⟩, after, unread⟩ :=
    view.enterDup call rfl keep (loaded small) frames (environment small)
      (locking small) small (kept (by decide)) held (away (by decide)) apart
      (kept (by decide +kernel)) (kept (by decide +kernel)) zero leg gaps
      (dispatch small) suf.key.2 suf.cell true
  rw [sig] at eval
  exact ⟨items, array, v, ⟨s, t, u, capacity, entry, start, run, eval, path, call,
    chosen, mask, backup, saved, view, keep, trace, state, after, unread, args⟩, run.2.1⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
