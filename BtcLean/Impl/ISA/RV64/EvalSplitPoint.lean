import BtcLean.Impl.ISA.RV64.EvalSplitRead

/-!
  # RV64 locking script dispatch with an occupied stack

  The first token starts at position zero. Its allocator protects the
  existing headers and every inherited payload as well as the caller.

  Checked claims:
  * The read reaches the linked dispatch with the fresh vector.
  * The stack, caller frame and executable bytes remain available.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}

/-- A first nonempty push reaches dispatch at position zero without
changing the incoming stack, even when earlier scripts filled it. -/
theorem Context.firstWithStack
    (ctx : Context p live m r bias fn sp guard canary data stop (op :: tail))
    (prior : Inherited p live m r items array count)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length)
    (runtime : Payload.Runtime p (protect live items array count) response
      (bias + coreRV64EvalScriptBase) sp ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    let k := token.data.length
    ∃ buf t, Allocated p (protect live items array count) response base sp buf k ⟨base, r, m⟩ t ∧
      t.pc = base + 400 ∧ t.regs 10 = 1 ∧ readLE t.mem (sp + 204) 4 = word token.opcode.toNat ∧
      Output.Holds t.mem (sp + 312) buf (buf + word k) token.data ∧
      Position p live base sp guard canary stop r m items array count buf k
        (data + word token.byteSize) t 0 := by
  let base := bias + coreRV64EvalScriptBase
  have env := ctx.env
  have reader : Inputs p (protect live items array count) m base sp guard data
      (op :: tail).length :=
    ⟨protectSpan env.caller, protectSpan env.child, env.aligned, protectSpan env.script,
      protectSpan env.key, protectSpan env.reader, ⟨protectSpan env.alloc.1, env.alloc.2⟩,
      ⟨protectSpan env.release.1, env.release.2⟩⟩
  obtain ⟨buf, t, path, pc, regs, ok, ver, index, active, last, refs, depth, countReg,
      policy, cursor, opcode, fresh, vec, heap, saved, frame, exit, keep, mask,
      zero⟩ :=
    first ctx.prog reader ctx.readable ctx.small parse pos runtime
  have kept : Kept live sp heap t.mem := keep.prior fun _ h => .inl (.inl h)
  have same (off : Word) (lo : 336 ≤ off.toNat) (hi : off.toNat + 8 ≤ 1744) :=
    kept.slot env.caller off hi (by omega) (by omega)
  have stable : Stable p live base sp guard canary r m t.mem :=
    ⟨refs, depth, countReg, ⟨_, _, ctx.prog.storage, by have := ctx.small; omega, mask⟩,
      policy.trans ctx.off,
      (same 336 (by decide) (by decide)).trans exit.alt,
      (same 344 (by decide) (by decide)).trans exit.last,
      copiedReads frame kept (fun _ _ _ _ _ => rfl),
      canaryAt ctx.copy exit.check kept (fun _ _ _ _ _ => rfl),
      saved, exit.saved, fun off lo hi => (same off (by omega) hi).trans (exit.kept off lo hi)⟩
  refine ⟨buf, t, path, pc, ok, opcode, vec, ⟨regs, ver, index, active, last⟩, stable,
    prior.read ctx.copy frame keep fresh, ⟨_, vec.1⟩, cursor, ?_, zero⟩
  intro a code image ex span
  unfold Allocated at path
  exact path.mapped image ex (protectSpan span)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
