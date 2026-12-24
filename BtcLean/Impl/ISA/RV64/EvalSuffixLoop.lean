import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceFirst

/-!
  # RV64 stack contents before a truncated push

  Checked claims:
  * The loop processes the entire nonempty data prefix in order.
  * It reaches the failing token at the cursor left by the last successful read.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix

open Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {bias fn sp guard canary data stop cursor buf array : Word}
  {r : Nat → Word} {m : Memory} {s : State} {cap count : Nat}
  {token : Script.Token} {op : UInt8} {program tail suffix : List UInt8}
  {items : Items} {tokens : List Script.Token}

private theorem splitRead
    (eq : Script.Token.readAll (op :: tail) = token :: tokens) :
    ∃ rest,
      Script.Token.read op tail = some (token, rest) ∧ Script.Token.readAll rest = tokens := by
  cases read : Script.Token.read op tail with
  | none => rw [Script.Token.readAll_of_read_none read] at eq; contradiction
  | some pair =>
    obtain ⟨head, rest⟩ := pair
    rw [Script.Token.readAll_of_read_some read, List.cons.injEq] at eq
    exact ⟨rest, by rw [eq.1], eq.2⟩

/-- After the remaining complete pushes the cursor points to the
first failed read and every earlier payload is on the stack. -/
theorem loop {allTokens : List Script.Token}
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (runtime : Sequence.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ allTokens)
    (prefixRun : Reached p live response (bias + coreRV64EvalScriptBase) fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ items array count buf cap s)
    (current : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array count buf cap cursor s)
    (pc : s.pc = nextPC (bias + coreRV64EvalScriptBase) suffix)
    (src : Source p live sp stop r m cursor suffix)
    (bad : ¬ Spend.Parses suffix)
    (eq : Script.Token.readAll suffix = tokens)
    (bounds : ∀ tok ∈ tokens, 0 < tok.data.length ∧ tok.data.length ≤ 520)
    (part : ∀ token ∈ tokens, token ∈ Script.Token.readAll program)
    (occupied : items ≠ [])
    (prior : allTokens.map Script.Token.data =
      items.map Prod.snd ++ tokens.map Script.Token.data)
    (limit : items.length + tokens.length ≤ 1000) :
    let base := bias + coreRV64EvalScriptBase
    ∃ final fresh capacity dest k t atCursor next rest,
      Reached p live response base fn sp ⟨base, r, m⟩ final fresh capacity dest k t ∧
      t.pc = base + 372 ∧
      Current p live base sp guard canary stop r m final fresh capacity dest k atCursor t ∧
      Source p live sp stop r m atCursor (next :: rest) ∧
      Script.Token.read next rest = none ∧
      final.map Prod.snd = items.map Prod.snd ++ tokens.map Script.Token.data := by
  rw [nextPC, ite_eq_right (fun h : suffix = [] => bad (h.symm ▸ Spend.parses_nil))] at pc
  induction tokens generalizing items array count buf cap s cursor suffix with
  | nil =>
    obtain _ | ⟨op, tail⟩ := suffix
    · exact (bad Spend.parses_nil).elim
    refine ⟨_, _, _, _, _, _, _, _, _, prefixRun, pc, current, src, ?_, by simp⟩
    cases read : Script.Token.read op tail with
    | none => rfl
    | some pair =>
      obtain ⟨head, rest⟩ := pair
      rw [Script.Token.readAll_of_read_some read] at eq
      contradiction
  | cons token more ih =>
    obtain _ | ⟨op, tail⟩ := suffix
    · exact (bad Spend.parses_nil).elim
    obtain ⟨rest, parse, later⟩ := splitRead eq
    have invalid : ¬ Spend.Parses rest :=
      fun good => bad ((Spend.parses_cons ..).mpr ⟨_, _, parse, good⟩)
    have remains : rest ≠ [] := fun h => invalid (h.symm ▸ Spend.parses_nil)
    obtain ⟨⟨pos, bound⟩, limits⟩ := List.forall_mem_cons.mp bounds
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
    rw [nextPC, ite_eq_right remains] at entry
    obtain ⟨_, _, _, _, _, _, _, _, _, run, site, result, source, fail, order⟩ :=
      ih path advanced entry next invalid later limits
        (fun item member => part item (by simp [member]))
        (by simp) (by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using prior)
        (by simp only [List.length_cons, List.length_append, List.length_nil] at limit ⊢; omega)
    exact ⟨_, _, _, _, _, _, _, _, _, run, site, result, source, fail, by simp [order]⟩

/-- The first push initializes the checked stack. Every subsequent
complete read advances the same loop until the first malformed push. -/
theorem toFailure
    (setup : Setup p live m r bias fn sp guard canary data stop (op :: tail))
    (bad : ¬ Spend.Parses (op :: tail))
    (eq : Script.Token.readAll (op :: tail) = token :: tokens)
    (bounds : ∀ tok ∈ token :: tokens, 0 < tok.data.length ∧ tok.data.length ≤ 520)
    (limit : (token :: tokens).length ≤ 1000)
    (runtime : Sequence.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ (token :: tokens)) :
    let base := bias + coreRV64EvalScriptBase
    ∃ items array count buf cap t cursor next rest,
      Reached p live response base fn sp ⟨base, r, m⟩ items array count buf cap t ∧
      t.pc = base + 372 ∧
      Current p live base sp guard canary stop r m items array count buf cap cursor t ∧
      Source p live sp stop r m cursor (next :: rest) ∧
      Script.Token.read next rest = none ∧
      items.map Prod.snd = (token :: tokens).map Script.Token.data := by
  obtain ⟨rest, parse, later⟩ := splitRead eq
  have invalid : ¬ Spend.Parses rest :=
    fun good => bad ((Spend.parses_cons ..).mpr ⟨_, _, parse, good⟩)
  obtain ⟨⟨pos, bound⟩, limits⟩ := List.forall_mem_cons.mp bounds
  have member : token ∈ Script.Token.readAll (op :: tail) := by rw [eq]; simp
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
  obtain ⟨_, _, _, _, _, _, _, _, _, run, pc, result, src, fail, order⟩ :=
    loop setup runtime prefixRun current entry (setup.source.drop parse) invalid later limits
      (fun item mem => by rw [eq]; simp [mem]) (by simp) rfl
      (by simp only [List.length_cons, List.length_nil] at limit ⊢; omega)
  exact ⟨_, _, _, _, _, _, _, _, _, run, pc, result, src, fail, by simpa using order⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Suffix
