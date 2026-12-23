import BtcLean.Impl.ISA.X86.EvalPayloadSequencePrefix
import BtcLean.Impl.ISA.X86.EvalSuffixRead

/-!
  # A maximal nonempty prefix of bounded data pushes

  Run the existing first insertion and checked iteration steps for the
  tokens returned by readAll. The remaining bytes cannot be empty
  because the script does not parse.

  Checked claims:
  * The stack contains every complete payload in script order.
  * The next invocation reaches a checked failed reader return with its
    actual cursor, stack, allocation and interpreter frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Script (Token)
open Spend (Parses parses_cons parses_nil)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m : Memory} {f : Flags}
  {r : Nat → Word} {bias fn sp low fs err canary ret data stop : Word}
  {program : List UInt8} {tokens more : List Token} {response : State → Option State}
  {h : Mark}

private theorem prefixRun
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (runtime : Runtime p live response bias fn sp low fs err canary ret data stop r f m
      program tokens)
    (run : History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h)
    (state : Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h)
    (remaining : Suffix data program h.cursor h.rest)
    (reads : Token.readAll h.rest = more) (invalid : ¬Parses h.rest)
    (bounds : ∀ t ∈ more, 0 < t.data.length ∧ t.data.length ≤ 520)
    (small : h.items.length + more.length ≤ 1000) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ g op tail, History p live response bias fn sp low fs data stop program
      ⟨base, r, f, m, fs⟩ g ∧ Current p live r m base low sp fs err ret stop g ∧
      Suffix data program g.cursor (op :: tail) ∧ g.rest = op :: tail ∧
      Token.read op tail = none ∧ g.items.map Prod.snd =
        h.items.map Prod.snd ++ more.map Token.data := by
  induction more generalizing h with
  | nil =>
    cases pending : h.rest with
    | nil => exact False.elim (invalid (pending.symm ▸ parses_nil))
    | cons op tail =>
      rw [pending] at reads remaining
      cases parse : Token.read op tail with
      | none => exact ⟨h, op, tail, run, state, remaining, pending, parse, by simp⟩
      | some pair =>
        obtain ⟨token, rest⟩ := pair
        rw [Token.readAll_of_read_some parse] at reads
        contradiction
  | cons token more ih =>
    cases pending : h.rest with
    | nil => exact False.elim (invalid (pending.symm ▸ parses_nil))
    | cons op tail =>
      rw [pending] at reads remaining invalid
      cases parse : Token.read op tail with
      | none =>
        rw [Token.readAll_of_read_none parse] at reads
        contradiction
      | some pair =>
        obtain ⟨next, rest⟩ := pair
        rw [Token.readAll_of_read_some parse] at reads
        obtain ⟨rfl, later⟩ := List.cons.inj reads
        obtain ⟨⟨pos, size⟩, limits⟩ := List.forall_mem_cons.mp bounds
        rw [List.length_cons] at small
        obtain ⟨g, ptr, path, point, suffix, atRest, items⟩ :=
          state.step prog env object runtime run pending remaining parse pos size (by omega)
        have bad : ¬Parses g.rest := by
          rw [atRest]
          exact fun h => invalid ((parses_cons ..).mpr ⟨_, _, parse, h⟩)
        obtain ⟨last, byte, xs, history, current, left, raw, fail, order⟩ :=
          ih path point suffix (by rw [atRest, later]) bad limits
            (by simp only [items, List.length_append, List.length_cons, List.length_nil]; omega)
        exact ⟨last, byte, xs, history, current, left, raw, fail, by simp [order, items]⟩

/-- The execution contains the linked insertions of the full decoded
prefix followed by the CALL and RET of the first failing read. -/
def FailedRead (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs data stop : Word) (program : List UInt8)
    (s : State) (h : Mark) (test : State) : Prop :=
  let base := bias + coreAMD64EvalScriptBase
  History p live response bias fn sp low fs data stop program s h ∧
  h.items.map Prod.snd = (Token.readAll program).map Token.data ∧
  Suffix data program h.cursor h.rest ∧
  (∃ op tail, h.rest = op :: tail ∧ Token.read op tail = none) ∧
  (∃ call, Invoke p base sp fs stop h call ∧ Returns p call (· = test)) ∧
  test.pc = base + 533 ∧ test.regs 0 = 0 ∧ readLE test.mem (sp + 180#64) 4 = 0xff ∧
  readLE test.mem (sp + 184#64) 8 = h.cursor + word (failedAdvance h.rest)

/-- A nonempty decoded prefix of at most 1,000 bounded data pushes
reaches the failed read with the original caller and all live storage. -/
theorem reachFailedRead
    (prog : Program p m (bias + coreAMD64EvalScriptBase) sp fs err canary ret r data stop program)
    (env : Inputs p live m r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length)
    (empty : Output.Header m (r 7) 0 0 0) (apart : Eval.Outside err (r 9) (r 7) 24)
    (object : Numeric.Outside live low (r 7) (r 6) 32)
    (small : program.length ≤ 10000) (off : (r 2).truncate 32 &&& 64 = 0)
    (pos : 1 ≤ (Token.readAll program).length)
    (depth : (Token.readAll program).length ≤ 1000)
    (bounds : ∀ t ∈ Token.readAll program, 0 < t.data.length ∧ t.data.length ≤ 520)
    (invalid : ¬Parses program)
    (runtime : Runtime p live response bias fn sp low fs err canary ret data stop r f m
      program (Token.readAll program)) :
    let base := bias + coreAMD64EvalScriptBase
    ∃ h test heap, FailedRead p live response bias fn sp low fs data stop program
      ⟨base, r, f, m, fs⟩ h test ∧ ExitFrame p heap base sp fs ret err r ∧
      Point p live r m low sp fs err ret stop h.array h.count h.items h.buf h.cap
        (base + 533) (h.cursor + word (failedAdvance h.rest)) h.items.length [] test := by
  cases program with
  | nil => exact False.elim (invalid parses_nil)
  | cons op tail =>
    cases parse : Token.read op tail with
    | none =>
      rw [Token.readAll_of_read_none parse, List.length_nil] at pos
      omega
    | some pair =>
      obtain ⟨token, rest⟩ := pair
      rw [Token.readAll_of_read_some parse] at runtime bounds depth
      obtain ⟨⟨nonempty, limit⟩, further⟩ := List.forall_mem_cons.mp bounds
      obtain ⟨h, heap, ptr, run, state, remaining, exit, atRest, items⟩ :=
        begin prog env empty apart small off parse nonempty limit runtime
      have bad : ¬Parses h.rest := by
        rw [atRest]
        exact fun h => invalid ((parses_cons ..).mpr ⟨_, _, parse, h⟩)
      obtain ⟨g, byte, xs, history, current, left, pending, fail, order⟩ :=
        prefixRun prog env object runtime run state remaining (congrArg Token.readAll atRest)
          bad further (by simpa [items, Nat.add_comm] using depth)
      obtain ⟨call, test, invoke, returned, point, no, opcode⟩ :=
        current.failedRead prog env object left pending fail
      rw [← pending] at left point
      exact ⟨g, test, heap,
        ⟨history, by simp [Token.readAll_of_read_some parse, order, items],
          left, ⟨byte, xs, pending, fail⟩, ⟨call, invoke, returned⟩, point.site, no, opcode,
          point.iter⟩, exit, point⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Sequence
