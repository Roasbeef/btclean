import BtcLean.Impl.ISA.X86.InterpreterRotCode
import BtcLean.Impl.ISA.X86.InterpreterShuffle
import BtcLean.Impl.ISA.X86.InterpreterSwapCode
import BtcLean.Impl.ISA.X86.InterpreterTwoSwapCode

/-!
  # OP_SWAP, OP_ROT and OP_2SWAP on x86-64

  Checked claims:
  * `swapRuns`, `rotRuns` and `twoSwapRuns`: the three opcodes have the
    result of the reference and make no request for storage. If an element
    is missing they fail with the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- OP_SWAP. -/
theorem swapRuns : StackGrows 0 0x7c := by
  refine StackGrows.shuffle .swap 2 (pc := 7399) (fun b frame few => swapFew b frame few)
    swapExit (by decide) rfl (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  replace h := h.fewer
  match mid, size with
  | [a, b], _ => ?_
  obtain ⟨head, at_, heads, body⟩ := h.tops fixed
  have ha := heads 0 (by simp)
  have hb := heads 1 (by simp)
  have ends := h.exits fixed
  simp only [HeaderOf, List.getElem_cons_zero, List.getElem_cons_succ, word, Nat.mul_zero,
    Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ha hb
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, moved, keep, h0, h1, h2, h3, h4, h5⟩ :=
    swapMove (f := f) (fs := fsU) body ends top frame at_ ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2
  have stage := h.permute fixed (new := [b, a]) (by simp) at_ keep (fun i lt => ?_)
    (.swap a b [])
  · exact .code path ((script ▸ moved).checking (by simp) (path.direction.trans df) stage
      (done _ (by simp [stackItems, Script.Interpreter.shuffle])))
  · match i, lt with
    | 0, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨h0, h1, h2⟩
    | 1, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨h3, h4, h5⟩

/-- OP_ROT. -/
theorem rotRuns : StackGrows 0 0x7b := by
  refine StackGrows.shuffle .rot 3 (pc := 7203) (fun b frame few => rotFew b frame few)
    rotExit (by decide) rfl (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  replace h := h.fewer
  match mid, size with
  | [a, b, c], _ => ?_
  obtain ⟨head, at_, heads, body⟩ := h.tops fixed
  have ha := heads 0 (by simp)
  have hb := heads 1 (by simp)
  have hc := heads 2 (by simp)
  have ends := h.exits fixed
  simp only [HeaderOf, List.getElem_cons_zero, List.getElem_cons_succ, word, Nat.mul_zero,
    Nat.mul_one, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ha hb hc
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, moved, keep, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    rotMove (f := f) (fs := fsU) body ends top frame at_ ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1
      hb.2.2 hc.1 hc.2.1 hc.2.2
  have stage := h.permute fixed (new := [b, c, a]) (by simp) at_ keep (fun i lt => ?_)
    (List.perm_append_comm (l₁ := [b, c]) (l₂ := [a]))
  · exact .code path ((script ▸ moved).checking (by simp) (path.direction.trans df) stage
      (done _ (by simp [stackItems, Script.Interpreter.shuffle])))
  · match i, lt with
    | 0, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨h0, h1, h2⟩
    | 1, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨h3, h4, h5⟩
    | 2, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨h6, h7, h8⟩

/-- OP_2SWAP. -/
theorem twoSwapRuns : StackGrows 0 0x72 := by
  refine StackGrows.shuffle .twoSwap 4 (pc := 5392) (fun b frame few => twoSwapFew b frame few)
    twoSwapExit (by decide) rfl (fun _ _ _ _ => rfl) (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  replace h := h.fewer
  match mid, size with
  | [a, b, c, d], _ => ?_
  obtain ⟨head, at_, heads, body⟩ := h.tops fixed
  have ha := heads 0 (by simp)
  have hb := heads 1 (by simp)
  have hc := heads 2 (by simp)
  have hd := heads 3 (by simp)
  have ends := h.exits fixed
  simp only [HeaderOf, List.getElem_cons_zero, List.getElem_cons_succ, word, Nat.mul_zero,
    Nat.mul_one, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at ha hb hc hd
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, moved, keep, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ :=
    twoSwapMove (f := f) (fs := fsU) body ends top frame at_ ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1
      hb.2.2 hc.1 hc.2.1 hc.2.2 hd.1 hd.2.1 hd.2.2
  have stage := h.permute fixed (new := [c, d, a, b]) (by simp) at_ keep (fun i lt => ?_)
    (List.perm_append_comm (l₁ := [c, d]) (l₂ := [a, b]))
  · exact .code path ((script ▸ moved).checking (by simp) (path.direction.trans df) stage
      (done _ (by simp [stackItems, Script.Interpreter.shuffle])))
  · match i, lt with
    | 0, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨x0, x1, x2⟩
    | 1, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨x3, x4, x5⟩
    | 2, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨x6, x7, x8⟩
    | 3, _ => simpa [HeaderOf, word, BitVec.add_assoc] using ⟨x9, x10, x11⟩

end BtcLean.Impl.ISA.X86.Interpreter
