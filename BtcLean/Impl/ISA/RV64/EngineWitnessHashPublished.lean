import BtcLean.Impl.ISA.RV64.EngineWitnessHashStack

/-!
  # The selected RV64 caller publishes a third stack item

  Checked claims:
  * Every admitted SHA-256, Write and Sum scratch choice reaches the
    same four stack stores through checked client instructions.
  * Both input slices survive. The new slice has length and capacity
    twenty and points at the hash of the second input.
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

variable {heap : Memory} {base : Word} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c : State}


/-- The handler has published the filled object and reached the
instruction just after its last store. -/
def PlacedHash (b c : State) : Prop :=
  CheckedTrace permissions b c ∧ c.pc = btcdRV64OpcodeHash160Base + 394 ∧
    c.regs 2 = hashBase old + 136 ∧ c.regs 27 = 0x6000 ∧ HashUpdate b.mem c.mem

/-- Each sequence of explicit primitive responses reaches this
publication, with a continuation starting at that very state. -/
def HashThroughIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token)
    (next : State → Prop) : Prop :=
  ∃ u, ShaAt m i sig h signature key u ∧ ShaRequest u ∧
    ∀ first, ∃ back t w, shaReply first u = some back ∧
      WriteAt m sig signature key u back t w ∧
      ∀ second, ∃ v s, writeReply second w = some v ∧ AfterWrite m sig signature key u w v ∧
        SumAt m sig signature key u v s ∧
        ∀ third, ∃ out a b c, sumReply third s = some out ∧
          AfterSum m sig signature key u s out ∧
          AfterRipemd m sig signature key out a ∧ AfterHash m sig signature key a b ∧
          PlacedHash b c ∧ PublishedStack m c.mem sig signature key ∧ next c

/-- The same checkpoint in the original zero-filled caller. -/
def HashThrough (i count : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (next : State → Prop) : Prop :=
  HashThroughIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key next

/-- A continuation can use the actual publication state and all
three live stack items without changing any response choices. -/
theorem HashThroughIn.continueWith {initial : Memory} {P Q : State → Prop}
    (reach : HashThroughIn initial i sig h signature key P)
    (step : ∀ b c, PlacedHash b c →
      PublishedStack initial
        c.mem sig signature key → P c → Q c) :
    HashThroughIn initial i sig h signature key Q := by
  obtain ⟨u, run, request, returns⟩ := reach
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, again⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, a, b, c, answer, sum, left, right, place, stack, more⟩ := again third
  exact ⟨out, a, b, c, answer, sum, left, right, place, stack, step b c place stack more⟩

/-- The original caller specializes this continuation to its initial memory. -/
theorem HashThrough.continueWith {P Q : State → Prop}
    (reach : HashThrough i count sig h signature key P)
    (step : ∀ b c, PlacedHash b c →
      PublishedStack (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
        c.mem sig signature key → P c → Q c) :
    HashThrough i count sig h signature key Q :=
  HashThroughIn.continueWith reach step

/-- The caller reaches the post-store checkpoint under all three
independently chosen scratch memories. -/
def HashPublishedIn (m : Memory) (i : Nat) (sig h : List UInt8)
    (signature key : Script.Token) : Prop :=
  HashThroughIn m i sig h signature key fun _ => True

/-- The same checkpoint in the original zero-filled caller. -/
def HashPublished (i count : Nat) (sig h : List UInt8) (signature key : Script.Token) : Prop :=
  HashPublishedIn (DigestLayout.memory i count sig (Script.payToPubKeyHashScript h))
    i sig h signature key

/-- The linked handler publishes the digest of the actual second
unlocking item above the unchanged signature and public key. -/
theorem hashPublishedIn {initial : Memory}
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed initial
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    HashPublishedIn initial i sig h signature key := by
  obtain ⟨u, run, request, returns⟩ := hashReturnedIn valid fit unlock size ok
  refine ⟨u, run, request, ?_⟩
  intro first
  obtain ⟨back, t, w, reply, prev, next⟩ := returns first
  refine ⟨back, t, w, reply, prev, ?_⟩
  intro second
  obtain ⟨v, s, yes, after, enter, again⟩ := next second
  refine ⟨v, s, yes, after, enter, ?_⟩
  intro third
  obtain ⟨out, a, b, answer, sum, left, right⟩ := again third
  obtain ⟨c, run, pc, top, g, change⟩ := right.place (DigestLayout.setupIn ok).1
  exact ⟨out, a, b, c, answer, sum, left, right, ⟨run, pc, top, g, change⟩,
    change.stack right, trivial⟩

/-- The original caller specializes this path to its initial memory. -/
theorem hashPublished (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20) :
    HashPublished i count sig h signature key :=
  hashPublishedIn valid fit unlock size (stock valid fit unlock size)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
