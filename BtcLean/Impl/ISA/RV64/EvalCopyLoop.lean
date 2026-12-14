import BtcLean.Impl.ISA.RV64.EvalCopyReader

/-!
  # RV64 operation counting after a one-byte push

  The first token consumed a byte without charging an operation.
  Before NOP k the interpreter has consumed k + 1 bytes and charged
  k operations. If the last NOP is within the limit, it checks
  the depth before returning.

  Checked claims:
  * The reader reaches the last NOP after up to 201 earlier NOPs.
  * One through 201 following NOPs return true through the saved link
    and preserve the post-push stack outside the private frames.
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

/-- With at most 201 NOPs before the last one, the reader reaches
the last opcode with count n, position n + 1 and the frame intact. -/
theorem Suffix.beforeLast {op : UInt8}
    (prog : Program p m base sp guard canary r data stop (op :: List.replicate (n + 1) 97))
    (inputs : NopInputs p s.mem r base sp)
    (start : AfterRead r s.mem s.mem sp)
    (readAt : ∀ {t : State} {k : Nat} {rest : List UInt8}, CheckedTrace p s t →
      Waiting base sp (data + word (k + 1)) stop (k + 1) k r t →
      AfterRead r s.mem t.mem sp → ExitFrame p saved t.mem base sp guard canary r →
      (List.replicate (n + 1) (97 : UInt8)).drop k = 97 :: rest →
      CheckedArrives p t (fun u =>
        DecodedAt base sp (data + word (k + 1)) stop (k + 1) k 97 r u ∧
        AfterRead r s.mem u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r))
    (waiting : Waiting base sp (data + 1) stop 1 0 r s)
    (exit : ExitFrame p saved s.mem base sp guard canary r)
    (bound : n ≤ 201) :
    CheckedArrives p s (fun u =>
      DecodedAt base sp (data + word (n + 1)) stop (n + 1) n 97 r u ∧
      AfterRead r s.mem u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r) := by
  have rest (k : Nat) (le : k ≤ n) :
      (List.replicate (n + 1) (97 : UInt8)).drop k = 97 :: List.replicate (n - k) 97 := by
    rw [List.drop_replicate, show n + 1 - k = n - k + 1 by omega, List.replicate_succ]
  have prefixRun (k : Nat) (le : k ≤ n) :
      CheckedArrives p s (fun t =>
        Waiting base sp (data + word (k + 1)) stop (k + 1) k r t ∧
        AfterRead r s.mem t.mem sp ∧ ExitFrame p saved t.mem base sp guard canary r) := by
    induction k with
    | zero => exact ⟨s, .refl, waiting, start, exit⟩
    | succ k ih =>
      obtain ⟨t, path, atByte, frame, savedAt⟩ := ih (by omega)
      obtain ⟨u, read, decoded, after, keep⟩ :=
        readAt path atByte frame savedAt
          (rest k (by omega))
      have view := prog.view.drop (k := k + 1 + 1) (by simp; omega)
      rw [List.drop_succ_cons, rest (k + 1) le] at view
      have addr : data + word (k + 1) + 1 = data + word (k + 1 + 1) := by
        rw [BitVec.add_assoc, word, word, BitVec.ofNat_add (k + 1) 1]
        rfl
      obtain ⟨v, step, next, safe, liveAt⟩ :=
        repeatNop inputs prog.ready.safe prog.write decoded after keep (by omega)
          (by omega) (by rw [addr]; exact view.live)
      rw [addr] at next
      exact ⟨v, (path.trans read).trans step, next, safe, liveAt⟩
  obtain ⟨t, path, atByte, frame, savedAt⟩ := prefixRun n le_rfl
  obtain ⟨u, read, decoded, after, keep⟩ :=
    readAt path atByte frame savedAt
      (rest n le_rfl)
  exact ⟨u, path.trans read, decoded, after, keep⟩

/-- With one through 201 NOPs after a one-byte push, the reader consumes each
byte and the handler passes both limits. The linked return restores
the saved registers and clears the optional error. -/
theorem Suffix.loopWith {op : UInt8}
    (prog : Program p m base sp guard canary r data stop (op :: List.replicate (n + 1) 97))
    (inputs : NopInputs p s.mem r base sp)
    (start : AfterRead r s.mem s.mem sp)
    (readAt : ∀ {t : State} {k : Nat} {rest : List UInt8}, CheckedTrace p s t →
      Waiting base sp (data + word (k + 1)) stop (k + 1) k r t →
      AfterRead r s.mem t.mem sp → ExitFrame p saved t.mem base sp guard canary r →
      (List.replicate (n + 1) (97 : UInt8)).drop k = 97 :: rest →
      CheckedArrives p t (fun u =>
        DecodedAt base sp (data + word (k + 1)) stop (k + 1) k 97 r u ∧
        AfterRead r s.mem u.mem sp ∧ ExitFrame p saved u.mem base sp guard canary r))
    (waiting : Waiting base sp (data + 1) stop 1 0 r s)
    (exit : ExitFrame p saved s.mem base sp guard canary r)
    (bound : n < 201) : Returns p s (Unchanged r s.mem sp) := by
  obtain ⟨u, path, decoded, after, keep⟩ :=
    beforeLast prog inputs start readAt waiting exit (by omega)
  have endPtr : data + word (n + 1) + 1 = stop := by
    have distance := prog.view.distance
    rw [List.length_cons, List.length_replicate, word, BitVec.ofNat_add (n + 1) 1] at distance
    rw [BitVec.add_assoc, show word (n + 1) + 1 = stop - data from distance.symm,
      BitVec.add_comm, BitVec.sub_add_cancel]
  exact Returns.prepend path
    (finishNop inputs prog.ready.safe prog.write decoded after keep bound endPtr)

/-- With one through 201 NOPs after OP_0, the reader consumes each
byte and the handler passes both limits. The linked return restores
the saved registers and clears the optional error. -/
theorem Suffix.loop
    (extra : Suffix p live m r base sp data ((0 : UInt8) :: List.replicate (n + 1) 97).length)
    (prog : Program p m base sp guard canary r data stop (0 :: List.replicate (n + 1) 97))
    (env : Inputs p live m r base sp guard canary)
    (prior : CopiedReads live r sp m s.mem)
    (run : ViaCopy p live response base sp fresh ⟨base, r, m⟩ s)
    (header : Output.Header s.mem (r 10) fresh (fresh + 24) (fresh + 24))
    (waiting : Waiting base sp (data + 1) stop 1 0 r s)
    (exit : ExitFrame p saved s.mem base sp guard canary r)
    (bound : n < 201) : Returns p s (Unchanged r s.mem sp) := by
  have start := extra.restart env prior
  have inputs := extra.nopInputs env prior header
  exact loopWith prog inputs start
    (fun path => extra.read prog prior start (Numeric.ViaNew.append run path))
    waiting exit bound

end BtcLean.Impl.ISA.RV64.Eval.Copy
