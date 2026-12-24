import BtcLean.Impl.ISA.RV64.EvalPayloadExcessLoop

/-!
  # RV64 EvalScript reaches the size error from entry

  Checked claims:
  * Only the first 1001 payloads occupy the returned stack, in script order.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Excess

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Verify (report)
open Sequence
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}


/-- Starting from the interpreter's null stack, initialization
and the first 1001 checked insertions reach the size error.
The cursor identifies the remaining suffix of the same program. -/
theorem toError
    (setup : Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (seq : Spend.PushSequence (op :: tail) tokens) (depth : 1001 ≤ tokens.length)
    (runtime : Sequence.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ tokens) :
    let base := bias + coreRV64EvalScriptBase
    ∃ items array buf cap here suffix t,
      Reached p live response base fn sp ⟨base, r, m⟩ items array 1024 buf cap t ∧
      t.pc = base + 5608 ∧
      AtError p live base sp guard canary stop r m items array buf cap here t ∧
      Source p live sp stop r m here suffix ∧ Spend.PushSequence suffix (tokens.drop 1001) ∧
      items.map Prod.snd = (tokens.take 1001).map Script.Token.data := by
  obtain ⟨token, rest, more, rfl, parse, pos, bound, later⟩ := seq.read
  have member : token ∈ Script.Token.readAll (op :: tail) := by rw [seq.readAll]; simp
  obtain ⟨buf, ⟨site, rs, heap⟩, first, state, refs, policy⟩ :=
    readyWithRefs setup.prog setup.env setup.copy setup.maximum setup.readable setup.small
      setup.off parse pos bound runtime.reader
  have loc := state.1
  dsimp only at loc
  subst site
  obtain ⟨_, _, _, dst, _, _, _, _, _, _, _, _, _, empty, reader, payload,
    inputs, _, _, frame, _, kept, _⟩ := id state
  obtain ⟨header, bytes⟩ := runtime.alloc _ _ rfl _ _ first rfl reader
  have lib := runtime.library setup member
  have bulk := lib.after first setup.copy.copy.write frame kept reader
  obtain ⟨array, ptr, t, calls, alloc, storage, filled⟩ :=
    Payload.insert inputs (dst.symm ▸ empty) payload reader pos bound header bytes bulk
  obtain ⟨u, trace, entry, current⟩ :=
    firstAdvance setup parse pos first state refs policy calls alloc storage filled
  have prefixRun : Reached p live response (bias + coreRV64EvalScriptBase) fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ [(ptr, token.data)] array 1 buf token.data.length u :=
    ⟨buf, array, ptr, token.data, _, _, _, first, calls, trace, .refl⟩
  have need : 1000 ≤ more.length := by simpa using depth
  have part : ∀ item ∈ more.take 1000, item ∈ Script.Token.readAll (op :: tail) := by
    intro item mem
    rw [seq.readAll]
    exact List.mem_cons_of_mem _ (List.mem_of_mem_take mem)
  have next : Spend.PushSequence rest (more.take 1000 ++ more.drop 1000) := by
    rw [List.take_append_drop]
    exact later
  obtain ⟨_, _, _, _, _, _, _, run, pc, result, free, remaining, order⟩ :=
    loop setup runtime prefixRun current entry (setup.source.drop parse) next part
      (by simp) (by rw [List.take_append_drop]; rfl)
      (by rw [List.length_take, Nat.min_eq_left need]; rfl) (show 1 ≤ 1000 by decide)
  rw [List.take_succ_cons, List.drop_succ_cons]
  exact ⟨_, _, _, _, _, _, _, run, pc, result, free, remaining, by simpa using order⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
