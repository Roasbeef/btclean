import BtcLean.Impl.ISA.RV64.EvalPayloadData

/-!
  # Resuming RV64 EvalScript after a leading OP_0

  The copy helper returns with one empty item on the main stack.
  The size check reads its header before the interpreter selects
  the next token.

  Checked claims:
  * With a nonempty suffix, OP_0 advances to position one with zero
    charged operations and an empty reader vector.
  * The stack header, its fresh element and all preceding live reads
    outside the written regions survive the loop transition.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Copy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload (CopiedReads)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m heap out saved : Memory}
  {r : Nat → Word} {base sp guard canary data stop fresh : Word}
  {s t : State} {response : State → Option State} {n : Nat}

/-- After an initial OP_0 with more bytes to read, the interpreter
returns to the loop with one allocated empty item. The actual cursor
is one byte past the beginning and the operation count is zero. -/
theorem beginSuffix {op : UInt8} {tail : List UInt8}
    (prog : Program p m base sp guard canary r data stop (0 :: op :: tail))
    (env : Inputs p live m r base sp guard canary) (off : r 12 &&& 64 = 0)
    (small : (0 :: op :: tail).length ≤ 10000)
    (runtime : StackCopy.Runtime p live response (base + -0x4b752) (sp + -112) ⟨base, r, m⟩) :
    ∃ t fresh, ViaCopy p live response base sp fresh ⟨base, r, m⟩ t ∧
      StackMove.Allocation live p fresh ∧ Output.Header t.mem fresh 0 0 0 ∧
      Output.Header t.mem (r 10) fresh (fresh + 24) (fresh + 24) ∧
      CopiedReads live r sp m t.mem ∧ Waiting base sp (data + 1) stop 1 0 r t ∧
      Constants r sp data t.mem ∧
      ∃ saved, ExitFrame p saved t.mem base sp guard canary r := by
  obtain ⟨s, path, state, obj, ver, index, last, refs, count, policy, vec, mask⟩ :=
    readyAt prog env off small
  obtain ⟨⟨pc, regs, out⟩, fresh, via, alloc, elem, header, keep, addr, restored, saved, exit⟩ :=
    copied env path state runtime
  dsimp only at elem header keep addr restored exit
  subst pc
  obtain ⟨_, _, top, gp, tp, stack, _, err, cursor, depth, _, _, args, frame, _⟩ := state
  obtain ⟨_, st, g, th, _, stk, object, error, _, _, version, pos, _, _, _, endReg⟩ := restored
  have start := st.trans top
  have cur := stk.trans stack
  have head : Output.Header out (regs 9) fresh (fresh + 24) (fresh + 24) := cur.symm ▸ header
  have same := slot keep env.reserved
  have nextPc := (same 208 (by decide)).trans cursor
  have more : (data + 1).toNat < stop.toNat :=
    (prog.view.drop (k := 1) (by simp)).live
  obtain ⟨inv, read⟩ := inverse env args keep
  obtain ⟨next, trace, advance, active, held⟩ :=
    copyNext (n := 1) (pos := 0) exit.image exit.exec exit.access exit.aligned exit.alt exit.last
      start (by rw [cur]; exact env.copy.stackVec.2.1)
      (by rw [cur]; exact env.copy.stackVec.2.2.2.1) inv read head.1 head.2.1 (by decide)
      (by rw [nextPc, endReg, last]; exact more) (pos.trans index) (by decide)
  refine ⟨_, fresh, Numeric.ViaNew.append via trace, alloc, elem, header, ?_,
    ⟨rfl, ⟨(held _ (by decide)).trans start, (held _ (by decide)).trans (g.trans gp),
      (held _ (by decide)).trans (th.trans tp), (held _ (by decide)).trans cur,
      (held _ (by decide)).trans (object.trans obj), (held _ (by decide)).trans (error.trans err)⟩,
      (held _ (by decide)).trans (version.trans ver), advance, active,
      (held _ (by decide)).trans (endReg.trans last), ?_, (same _ (by decide)).trans depth,
      (same _ (by decide)).trans count, (same _ (by decide)).trans policy, nextPc,
      ?_, exit.alt, exit.last⟩, mask.after (same _ (by decide))
        ⟨same _ (by decide), same _ (by decide), same _ (by decide), same _ (by decide)⟩,
      saved, exit⟩
  · intro a k span low high obj
    exact (keep _ _ span low obj).trans (frame _ _ low high)
  · simp (disch := decide) only [References, same]
    exact refs
  · apply vec.after
    intro i hi
    rw [BitVec.add_assoc]
    exact same _ (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      change (312 + i % 2 ^ 64) % 2 ^ 64 + 8 ≤ 1744
      omega)

end BtcLean.Impl.ISA.RV64.Eval.Copy
