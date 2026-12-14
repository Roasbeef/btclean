import BtcLean.Impl.ISA.RV64.EvalPayloadExcessInsert

/-!
  # A checked prefix through the first excess item

  Checked claims:
  * Every item before the first excess push takes the ordinary checked loop.
  * The excess insertion branches to the stack-size error, preserving the suffix.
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


/-- Pushes through depth 1000 advance to the next iteration.
The next checked insertion reaches the size error and leaves any
later tokens unread at the exact advanced cursor. -/
theorem loop {allTokens : List Script.Token} {extras : List Script.Token}
    (setup : Setup p live m r bias fn sp guard canary data stop program)
    (runtime : Sequence.Runtime p live response bias fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ allTokens)
    (prefixRun : Reached p live response (bias + coreRV64EvalScriptBase) fn sp
      ⟨bias + coreRV64EvalScriptBase, r, m⟩ items array count buf cap s)
    (current : Current p live (bias + coreRV64EvalScriptBase) sp guard canary stop r m
      items array count buf cap cursor s)
    (pc : s.pc = nextPC (bias + coreRV64EvalScriptBase) suffix)
    (src : Source p live sp stop r m cursor suffix)
    (seq : Spend.PushSequence suffix (tokens ++ extras))
    (part : ∀ token ∈ tokens, token ∈ Script.Token.readAll program)
    (occupied : items ≠ [])
    (prior : allTokens.map Script.Token.data =
      items.map Prod.snd ++ (tokens ++ extras).map Script.Token.data)
    (limit : items.length + tokens.length = 1001) (small : items.length ≤ 1000) :
    let base := bias + coreRV64EvalScriptBase
    ∃ final fresh dest k here rest t,
      Reached p live response base fn sp ⟨base, r, m⟩ final fresh 1024 dest k t ∧
      t.pc = base + 5608 ∧
      AtError p live base sp guard canary stop r m final fresh dest k here t ∧
      Source p live sp stop r m here rest ∧ Spend.PushSequence rest extras ∧
      final.map Prod.snd = items.map Prod.snd ++ tokens.map Script.Token.data := by
  induction tokens generalizing items array count buf cap s cursor suffix with
  | nil => simp only [List.length_nil] at limit; omega
  | cons token more ih =>
    rw [List.cons_append] at seq
    have ne := seq.nil_iff.not.mpr (List.cons_ne_nil _ _)
    rw [nextPC, ite_eq_right ne] at pc
    obtain _ | ⟨op, tail⟩ := suffix
    · contradiction
    obtain ⟨head, rest, tokens, eq, parse, pos, bound, later⟩ := seq.read
    cases eq
    have pending : Sequence.Pending allTokens items token.data :=
      ⟨occupied, (more ++ extras).map Script.Token.data, prior⟩
    have next := src.drop parse
    obtain ⟨dest, t, read, returned, ok, opcode, vec, dispatch⟩ :=
      current.read setup pc src parse
        (runtime.read _ _ _ _ _ _ prefixRun pc current.stack _ pending)
    have heap := runtime.push _ _ _ _ _ _ _ _ _ prefixRun pc pending read returned
      dispatch.regs.1.1 vec dispatch.stack
    simp only [List.length_cons] at limit
    by_cases final : more = []
    · subst more
      rw [List.nil_append] at later
      have depth : items.length = 1000 := by simp only [List.length_nil] at limit; omega
      have room := capacity prefixRun depth
      subst count
      obtain ⟨ptr, u, place, entry, done⟩ :=
        insert setup dispatch returned ok opcode vec (le_max_right ..) depth parse
          (part _ (by simp)) pos bound heap
      exact ⟨_, _, _, _, _, _, _, prefixRun.next pc read returned place, entry, done,
        next, later, by simp⟩
    have length : 0 < more.length := List.length_pos_iff.mpr final
    obtain ⟨fresh, capacity, ptr, u, place, entry, advanced⟩ :=
      dispatch.insert setup returned ok opcode vec (le_max_right ..)
        (by omega)
        next parse (part _ (by simp)) pos bound heap
    have path := prefixRun.next pc read returned place
    obtain ⟨_, _, _, _, _, _, _, run, site, result, left, pending, order⟩ :=
      ih path advanced entry next later (fun item member => part item (by simp [member]))
        (by simp) (by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.cons_append, List.nil_append] using prior)
        (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
        (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)
    exact ⟨_, _, _, _, _, _, _, run, site, result, left, pending, by simp [order]⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Excess
