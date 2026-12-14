import BtcLean.Impl.ISA.X86.EvalItemOutcome

/-!
  # A checked x86-64 simulation of the singleton OP_NOP loop

  After the leading push, the byte cursor and abstract opcode
  position are one past the operation count. The machine is at
  the position update, before it tests for the script end.

  Checked claims:
  * Each successful OP_NOP advances the represented state using
    only checked instructions.
  * Exhaustion and the first excess operation reach a decoded
    return with the result of the independent interpreter.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (ExecState Token)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {live : Word → Prop}
  {base low sp fs err ret canary data stop fresh buf cap : Word}
  {n : Nat} {op : UInt8} {item : List UInt8} {s : State}

/-- The original script has one leading push and n OP_NOPs. After k
counted operations the checked join holds the same item, the cursor
has advanced k + 1 bytes and the remaining tokens are all OP_NOP. -/
def ItemLoop (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret data stop fresh buf cap : Word) (item : List UInt8) (n : Nat)
    (rest : List UInt8) (state : ExecState) (s : State) : Prop :=
  ∃ k left, k + left = n ∧ k ≤ 201 ∧ rest = List.replicate left 97 ∧
    state = Spend.nopState [item] (k + 1) k ∧
    ItemSite (ItemBytes fresh buf cap item) p live r m base low sp fs err ret data stop fresh k s

private theorem uncons {byte : UInt8} {tail : List UInt8} {left : Nat}
    (h : byte :: tail = List.replicate left 97) :
    ∃ j, left = j + 1 ∧ byte = 97 ∧ tail = List.replicate j 97 := by
  cases left with
  | zero => contradiction
  | succ j =>
    rw [List.replicate_succ, List.cons.injEq] at h
    exact ⟨j, rfl, h⟩

private theorem remaining {k j : Nat} (count : k + (j + 1) = n) (op : UInt8) :
    (op :: List.replicate n 97).drop (k + 1) = 97 :: List.replicate j 97 := by
  rw [List.drop_succ_cons, List.drop_replicate, show n - k = j + 1 by omega,
    List.replicate_succ]

/-- The checked x86-64 interpreter realizes the common Script loop
for the OP_NOP suffix of a singleton stack, including count errors. -/
theorem itemLoop (flags : Script.Flags) (checker : Script.SignatureChecker)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate n 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p (ItemBytes fresh buf cap item) low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data (op :: List.replicate n 97).length)
    (safe : err ≠ 0 → DisjointRead err 4 fresh 24 ∧ DisjointRead err 4 buf item.length) :
    Spend.RunLoop ⟨flags, .base, checker, op :: List.replicate n 97⟩
      (CheckedStep p) (CheckedStep p)
      (fun t => firstDecode (parcels t.mem t.pc) 15 = some (.ret, 1))
      (ItemLoop p live r m base low sp fs err ret data stop fresh buf cap item n)
      (ItemOutcome live r m low sp fs err ret fresh buf cap item n) := by
  constructor
  · rintro state s ⟨k, left, count, bound, endBytes, rfl, site⟩
    have zero : left = 0 := by simpa using (congrArg List.length endBytes).symm
    subst left n
    exact site.returns_end bound prog reserved env safe
  · rintro byte tail state s ⟨k, left, _, _, bytes, _⟩ read
    obtain ⟨_, _, rfl, rfl⟩ := uncons bytes
    contradiction
  · rintro byte tail state s token rest e ⟨k, left, count, bound, bytes, rfl, site⟩ read failed
    obtain ⟨j, rfl, rfl, rfl⟩ := uncons bytes
    have eq : some (⟨97, []⟩, List.replicate j 97) = some (token, rest) := read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    by_cases room : k < 201
    · rw [Spend.stepNop _ rfl (by simp) _ _ _ room] at failed
      contradiction
    have last : k = 201 := by omega
    subst k
    rw [Spend.stepOverLimit _ rfl _ _ _ (by decide)] at failed
    cases failed
    obtain ⟨before, after, path, dec, step, done⟩ :=
      site.returns_excess prog reserved env inputs safe (by simp; omega) (remaining count op)
    exact ⟨before, after, path, dec, step, by omega, rfl, done⟩
  · rintro bytes state s rest next ⟨k, left, count, bound, rfl, rfl, site⟩
      ⟨byte, tail, token, head, read, ok⟩
    obtain ⟨j, rfl, rfl, rfl⟩ := uncons head.symm
    have eq : some (⟨97, []⟩, List.replicate j 97) = some (token, rest) := read
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    by_cases room : k < 201
    · rw [Spend.stepNop _ rfl (by simp) _ _ _ room] at ok
      cases ok
      obtain ⟨_, t, path, done⟩ :=
        site.next prog reserved env inputs (by simp; omega) (remaining count op) room
      exact ⟨t, path, k + 1, j, by omega, room, rfl, rfl, done⟩
    have last : k = 201 := by omega
    subst k
    rw [Spend.stepOverLimit _ rfl _ _ _ (by decide)] at ok
    contradiction

/-- From the first position update the linked interpreter returns
the result of running the remaining OP_NOPs, with no further calls
to the allocator. -/
theorem ItemSite.returns_run (flags : Script.Flags) (checker : Script.SignatureChecker)
    (site : ItemSite (ItemBytes fresh buf cap item) p live r m base low sp fs err ret
      data stop fresh 0 s)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate n 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p (ItemBytes fresh buf cap item) low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data (op :: List.replicate n 97).length)
    (safe : err ≠ 0 → DisjointRead err 4 fresh 24 ∧ DisjointRead err 4 buf item.length) :
    Returns p s (ItemOutcome live r m low sp fs err ret fresh buf cap item n
      (Script.Interpreter.run ⟨flags, .base, checker, op :: List.replicate n 97⟩
        (List.replicate n 97) (Spend.nopState [item] 1 0))) :=
  (itemLoop flags checker prog reserved env inputs safe).returns_run
    (s := s) (bytes := List.replicate n 97) (state := Spend.nopState [item] 1 0)
    ⟨0, n, Nat.zero_add n, by decide, rfl, rfl, site⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
