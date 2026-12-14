import BtcLean.Impl.ISA.RV64.EngineWitnessHashAfter

/-!
  # RV64 btcd returns from HASH160 to Step

  Checked claims:
  * The handler, dispatcher and executeOpcode all execute their
    returns with the selected digest in the third stack slot.
  * Step resumes with both earlier items intact, input cursor two,
    charge two and the current opcode index still one.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q : State} {x : Word}


/-- The checked return path reaches Step's stack check. The actual
handler entry supplies the saved caller and tokenizer state. -/
def AfterPublication (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) (c t : State) : Prop :=
  HashReturns c t ∧ PublishedStack m t.mem sig signature key ∧
  PushAfter live m old (window 0) (window 2) 0x5000 0x6000 0x9000 1
    (Script.payToPubKeyHashScript h) 2 25 3 1 2 t ∧
  ∃ q, HashRunAt m i sig h signature key q ∧ HashKept q.mem t.mem

/-- The linked handler and both enclosing methods return for each
choice of scratch at the three primitive calls. -/
def HashStep (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  let m := DigestLayout.memory i count sig (Script.payToPubKeyHashScript h)
  HashThrough i count sig h signature key fun c =>
    ∃ t, AfterPublication m i sig h signature key c t

/-- After computing and publishing HASH160 of the selected second
unlocking item, the three real returns reach Step +214 with nil error. -/
theorem hashStep (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashStep i count sig h signature key := by
  have ok := DigestLayout.ordered valid fit (unlock.pairLength.trans (by decide))
    ((keyHashLength size).le.trans (by decide))
  obtain ⟨u, run, request, returns⟩ := hashPublished valid fit unlock size
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, again⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, a, b, c, answer, sum, left, right, place, stack, _⟩ := again third
  obtain ⟨q, start, kept⟩ := run.origin
  have held := kept.trans (place.higher prev after enter sum left right)
  obtain ⟨z, finished⟩ := place.leave stack
    (DigestLayout.code ok 35 rfl (by decide +kernel))
    (DigestLayout.reload ok 36 rfl (text 30 rfl (by decide +kernel)))
    (DigestLayout.reload ok 26 rfl (text 24 rfl (by decide +kernel))) (held.step start)
  have ctx := Split.parsed (data := 0x9000) (by decide) (by decide)
    (SplitFixture.locking ok) (keyHashParses size) ((keyHashLength size).le.trans (by decide))
  rw [keyHashLength size] at ctx
  have resume := finished.after start held stack (DigestLayout.setup ok).1
    (DigestLayout.image ok) ctx
  have same := finished.2.2.2.2.2.2
  exact ⟨out, a, b, c, answer, sum, left, right, place, stack, z, finished,
    same.symm ▸ stack, resume, q, start, same.symm ▸ held⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
