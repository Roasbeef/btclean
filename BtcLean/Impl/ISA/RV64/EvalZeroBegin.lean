import BtcLean.Impl.ISA.RV64.EvalZeroCopy
import BtcLean.Impl.ISA.RV64.EvalInitialZero

/-!
  # Resuming the RV64 loop after an encoded empty push

  The copy helper allocates one header, regardless of the width of the
  length field. The loop counts one token while its cursor accounts for
  every byte the reader consumed.

  Checked claims:
  * The linked interpreter reaches the next token with one occupied
    null slot and a reader that still has no storage.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Sequence

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp guard canary data stop : Word} {r : Nat → Word} {m : Memory}
  {op nextOp : UInt8} {tail rest : List UInt8}

private theorem afterCopy {base start : Word} {s : State}
    (env : Eval.Copy.Inputs p live m r base sp guard canary)
    (off : r 12 &&& 64 = 0) (more : start.toNat < stop.toNat)
    (path : CheckedTrace p ⟨base, r, m⟩ s)
    (state : Eval.Copy.ReadyAt p live m r base sp guard canary start s)
    (obj : s.regs 18 = r 11) (ver : s.regs 22 = 0) (index : s.regs 23 = 0)
    (last : s.regs 27 = stop) (refs : References s.mem sp)
    (count : readLE s.mem (sp + 72) 8 = 0)
    (policy : readLE s.mem (sp + 112) 8 = r 12 &&& 64)
    (vec : Output.Header s.mem (sp + 312) 0 0 0)
    (const : ∃ n, Storage m (r 11) data n ∧ n < 2 ^ 31 ∧ Constants r sp data s.mem)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ array t, Eval.Copy.ViaCopy p live response base sp array ⟨base, r, m⟩ t ∧
      AfterZero p live base sp guard canary stop r m array start t := by
  obtain ⟨⟨pc, regs, out⟩, fresh, via, alloc, elem, header, keep, addr, restored, saved, exit⟩ :=
    Eval.Copy.copied env path state runtime
  dsimp only at elem header keep addr restored exit
  subst pc
  obtain ⟨_, _, top, gp, tp, stack, _, err, cursor, depth, _, _, args, frame, _⟩ := state
  obtain ⟨_, st, g, th, _, stk, object, error, _, _, version, pos, _, _, _, endReg⟩ := restored
  have start := st.trans top
  have cur := stk.trans stack
  have head : Output.Header out (regs 9) fresh (fresh + 24) (fresh + 24) := cur.symm ▸ header
  have same := Eval.Copy.slot keep env.reserved
  obtain ⟨_, store, size, mask⟩ := const
  have nextPc := (same 208 (by decide)).trans cursor
  obtain ⟨inv, read⟩ := Eval.Copy.inverse env args keep
  obtain ⟨next, trace, advance, active, held⟩ :=
    copyNext (n := 1) (pos := 0) exit.image exit.exec exit.access exit.aligned exit.alt exit.last
      start (by rw [cur]; exact env.copy.stackVec.2.1)
      (by rw [cur]; exact env.copy.stackVec.2.2.2.1) inv read head.1 head.2.1 (by decide)
      (by rw [nextPc, endReg, last]; exact more) (pos.trans index) (by decide)
  have run := Numeric.ViaNew.append via trace
  refine ⟨fresh, _, run, rfl,
    ⟨⟨(held _ (by decide)).trans start, (held _ (by decide)).trans (g.trans gp),
      (held _ (by decide)).trans (th.trans tp), (held _ (by decide)).trans cur,
      (held _ (by decide)).trans (object.trans obj), (held _ (by decide)).trans (error.trans err)⟩,
      (held _ (by decide)).trans (version.trans ver), advance, active,
      (held _ (by decide)).trans (endReg.trans last)⟩,
    ⟨?_, (same _ (by decide)).trans depth, (same _ (by decide)).trans count,
      ⟨_, _, store, size, mask.after (same _ (by decide))
        ⟨same _ (by decide), same _ (by decide), same _ (by decide), same _ (by decide)⟩⟩,
      (same _ (by decide)).trans (policy.trans off), exit.alt, exit.last, ?_,
      exit.check, saved, exit.saved, exit.kept⟩, alloc, header, elem, ?_, nextPc, ?_⟩
  · simp (disch := decide) only [References, same]
    exact refs
  · intro a k span low high apart
    exact (keep _ _ span low apart).trans (frame _ _ low high)
  · obtain ⟨_, finish, limit⟩ := vec
    rw [BitVec.add_assoc] at finish limit
    refine ⟨exit.empty, ?_, ?_⟩
    · rw [BitVec.add_assoc]
      exact (same 320 (by decide)).trans finish
    · rw [BitVec.add_assoc]
      exact (same 328 (by decide)).trans limit
  · intro a code image ex span
    exact run.mapped image ex span

/-- An empty push with more bytes to read returns to the loop with
one empty slot and the cursor at the first byte of the suffix. -/
theorem beginZeroLength
    (setup : Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (bound : op.toNat ≤ 78)
    (parse : Script.Token.read op tail = some (⟨op, []⟩, nextOp :: rest))
    (runtime : StackCopy.Runtime p live response (bias + coreRV64EvalScriptBase + -0x4b752)
      (sp + -112) ⟨bias + coreRV64EvalScriptBase, r, m⟩) :
    let base := bias + coreRV64EvalScriptBase
    ∃ array s, Eval.Copy.ViaCopy p live response base sp array ⟨base, r, m⟩ s ∧
      AfterZero p live base sp guard canary stop r m array
        (data + word (Script.Token.mk op []).byteSize) s := by
  have env := setup.copy
  obtain ⟨s, path, state, obj, ver, index, last, refs, count, policy, vec, mask⟩ :=
    Eval.Copy.readyZeroLength setup.prog env setup.off setup.readable setup.small bound parse
  exact afterCopy env setup.off (setup.source.drop parse).view.live path state obj ver index
    last refs count policy vec
    ⟨_, setup.prog.storage, by have := setup.small; omega, mask⟩ runtime

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
