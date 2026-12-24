import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceFirst

/-!
  # The complete push loop in the linked RV64 interpreter

  Checked claims:
  * An arbitrary legal suffix advances the cursor to the original end.
  * The occupied stack contains the old data followed by all decoded payloads.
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

/-- The remaining nonempty payloads all reach the stack in script
order. The final cursor is the original end, and balanced execution
reaches the interpreter's success branch. -/
theorem loop {allTokens : List Script.Token}
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (runtime : Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ allTokens)
    (prefixRun : Reached p live response (bias + coreRV64EvalScriptBase) fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ items array count buf cap s)
    (current : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array count buf cap cursor s)
    (pc : s.pc = nextPC (bias + coreRV64EvalScriptBase) suffix)
    (src : Source p live sp stop r m cursor suffix)
    (seq : Spend.PushSequence suffix tokens)
    (part : ∀ token ∈ tokens, token ∈ Script.Token.readAll program)
    (occupied : items ≠ [])
    (prior : allTokens.map Script.Token.data =
      items.map Prod.snd ++ tokens.map Script.Token.data)
    (limit : items.length + tokens.length ≤ 1000) :
    let base := bias + coreRV64EvalScriptBase
    ∃ final fresh capacity dest k t,
      Reached p live response base fn sp ⟨base, r, m⟩ final fresh capacity dest k t ∧
      t.pc = base + 11122 ∧
      Current p live base sp guard canary stop r m final fresh capacity dest k stop t ∧
      final.map Prod.snd = items.map Prod.snd ++ tokens.map Script.Token.data := by
  induction tokens generalizing items array count buf cap s cursor suffix with
  | nil =>
    have empty := seq.nil_iff.mpr rfl
    have endAt := src.view.empty.mpr empty
    rw [nextPC, ite_eq_left empty] at pc
    subst cursor
    exact ⟨_, _, _, _, _, _, prefixRun, pc, current, by simp⟩
  | cons token more ih =>
    have ne := seq.nil_iff.not.mpr (List.cons_ne_nil _ _)
    rw [nextPC, ite_eq_right ne] at pc
    obtain _ | ⟨op, tail⟩ := suffix
    · contradiction
    obtain ⟨head, rest, tokens, eq, parse, pos, bound, later⟩ := seq.read
    cases eq
    have pending : Sequence.Pending allTokens items token.data :=
      ⟨occupied, more.map Script.Token.data, prior⟩
    have next := src.drop parse
    obtain ⟨dest, t, read, returned, ok, opcode, vec, dispatch⟩ :=
      current.read setup pc src parse
        (runtime.read _ _ _ _ _ _ prefixRun pc current.stack _ pending)
    have heap := runtime.push _ _ _ _ _ _ _ _ _ prefixRun pc pending read returned
      dispatch.regs.1.1 vec dispatch.stack
    obtain ⟨fresh, capacity, ptr, u, place, entry, advanced⟩ :=
      dispatch.insert setup returned ok opcode vec (le_max_right ..)
        (by simp only [List.length_cons] at limit; omega)
        next parse (part _ (by simp)) pos bound heap
    have path := prefixRun.next pc read returned place
    obtain ⟨last, out, room, tmp, k, v, run, site, result, order⟩ :=
      ih path advanced entry next later (fun item member => part item (by simp [member]))
        (by simp) (by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using prior)
        (by simp only [List.length_cons, List.length_append, List.length_nil] at limit ⊢; omega)
    exact ⟨_, _, _, _, _, _, run, site, result, by simp [order]⟩

/-- The first linked reader and checked copy establish the invariant
used by every later iteration, including immediate exhaustion. -/
theorem toSuccess
    (setup : Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (seq : Spend.PushSequence (op :: tail) tokens) (limit : tokens.length ≤ 1000)
    (runtime : Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ tokens) :
    let base := bias + coreRV64EvalScriptBase
    ∃ items array count buf cap t,
      Reached p live response base fn sp ⟨base, r, m⟩ items array count buf cap t ∧
      t.pc = base + 11122 ∧
      Current p live base sp guard canary stop r m items array count buf cap stop t ∧
      items.map Prod.snd = tokens.map Script.Token.data := by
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
  obtain ⟨_, _, _, _, _, _, run, pc, result, order⟩ :=
    loop setup runtime prefixRun current entry (setup.source.drop parse) later
      (fun item mem => by rw [seq.readAll]; simp [mem]) (by simp) rfl
      (by simp only [List.length_cons, List.length_nil] at limit ⊢; omega)
  exact ⟨_, _, _, _, _, _, run, pc, result, by simpa using order⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
