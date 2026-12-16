import SailExecuteKeyDup

/-!
  # Dispatching OP_HASH160 on the duplicated key

  The next Step uses the opcode in the selected locking script.
  It charges one operation before transferring control to the
  actual linked handler.

  Checked claims:
  * The checked dispatch reaches the OP_HASH160 entry under the
    same certified instruction family and ordinary-RAM policy.
  * Both copies and the signature survive the dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live)
open PushFixture (ram ordinary)
open Spend (PushSequence keyHashLength keyHashEncoding)
open EngineWitness (Segment)
open Execute (PushReady PushItem PushControl AtHash)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The state at OP_HASH160 comes from the very next Step after DUP. -/
def Dispatched (m : Memory) (sig pk : List UInt8) (signature key : Script.Token)
    (s u t w : State) : Prop :=
  Duplicated m sig pk signature key s u t ∧
    CheckedTrace policy t w ∧
    AtHash policy live m old (EngineWitness.window 0) (EngineWitness.window 2)
      0x5000 0x6000 0x9000 1 pk 1 25 3 1 1 t w

/-- Under the ordinary RAM policy, the checked caller reaches the
actual OP_HASH160 handler immediately after the DUP step. -/
theorem Constructed.dispatch
    (built : Constructed m i sig (Script.payToPubKeyHashScript h) s)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ u t w, Dispatched m sig (Script.payToPubKeyHashScript h) signature key s u t w := by
  obtain ⟨u, t, dup⟩ := built.duplicate valid fit unlock size ok
  obtain ⟨_, env, _, _, _, _, free, parser, _, ctx, _, _, _, _, _,
    images, code, dispatch, table, _, _, _, calls⟩ := machine valid fit unlock size ok
  obtain ⟨_, stackFrame, array, _⟩ := calls _ _ _ _ s (execute_returned built.1)
  obtain ⟨_, _, _, _, success⟩ := dup_extends.returned built.1
  have lock : NewEngine.ParseInput ram live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h) := by
    rw [← keyHashLength size]
    exact ctx
  have small := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  obtain ⟨w, call, post⟩ := PushReady.hash (capacity := word 25) dup.2.2.2.2.1 (.inr rfl)
    success (dup_extends.setup env) (dup_extends.images images)
    (dup_extends.parser parser) (dup_extends.input lock)
    ⟨code.1, dup_extends.member .opcode code.2.1, code.2.2⟩
    ⟨dispatch.1, dup_extends.member .dispatch dispatch.2.1, dispatch.2.2⟩
    table (EngineWitness.clear (by decide) (by decide)) free (dup_extends.dispatch stackFrame)
    array (by decide) (by decide) small (by rw [keyHashLength size]; decide)
    (by simp [keyHashEncoding size])
  exact ⟨u, t, w, dup, call, post⟩

/-- The signature and both copies of the key are still at their
original offsets when OP_HASH160 receives control. -/
theorem Dispatched.items
    (run : Dispatched m sig pk signature key s u t w) :
    let main := EngineWitness.window 2
    PushItem policy live m old main 0xc000 0 0 sig.length signature w.mem ∧
      PushItem policy live m old main 0xc000 1 signature.byteSize sig.length key w.mem ∧
      PushItem policy live m old main 0xc000 2 signature.byteSize sig.length key w.mem ∧
      PushControl (EngineWitness.window 0) s.mem w.mem := by
  obtain ⟨⟨_, _, _, _, _, orig, top, copy, control, _⟩, _, post⟩ := run
  exact ⟨orig.keep post.previous (by decide) post.kept,
    top.keep post.previous (by decide) post.kept,
    copy.keep post.previous (by decide) post.kept, control.trans post.control⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Constructed.dispatch
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Dispatched.items

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
