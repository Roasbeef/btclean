import BtcLean.Impl.ISA.RuntimeData

/-!
  # Composing the allocations for a tokenizer error

  Only the caller's local error stores and the x86-64 return slot can
  change protected bytes between the two calls. Memory used by the
  string must survive those stores and the subsequent allocation.

  Checked claims:
  * A protected read outside the scratch area survives both helpers.
  * The boxed object still points to the exact concatenated message,
    even after the caller writes the error interface to its receiver.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)

/-- All protected reads disjoint from the given scratch area are preserved. -/
def Outside (protect : Word → Prop) (a : Word) (n : Nat) (m out : Memory) : Prop :=
  ∀ p k, Span protect p k → DisjointRead a n p k → readLE out p k = readLE m p k

/-- A readable allocated error and its message after both runtime calls. -/
def PackedError (protect readable : Word → Prop) (out : Memory) (obj : Word)
    (msg : List (BitVec 8)) : Prop :=
  ∃ ptr len, Storage protect readable obj 24 ∧ Storage protect readable ptr len.toNat ∧
    ErrorValueAt out obj ptr len ∧ stringBytes out ptr len.toNat = msg

variable {protect readable : Word → Prop} {m heap tmp out : Memory}
  {a p obj ptr len : Word} {n : Nat} {parts : List (Word × Word)} {msg : List (BitVec 8)}

/-- The two runtime calls preserve every protected read outside the
area written by the caller between them. -/
theorem outside_of_calls (first : Keeps protect m heap) (writes : Framed heap tmp a n)
    (second : Keeps protect tmp out) : Outside protect a n m out :=
  fun p k safe apart =>
    (second.read safe).trans ((writes p k apart).trans (first.read safe))

/-- Every protected byte outside the stack retains its original value. -/
theorem Outside.byte {k : Nat} (same : Outside protect a n m out) (covered : Span protect p k)
    (safe : DisjointRead a n p k) {i : Nat} (hi : i < k) :
    out (p + word i) = m (p + word i) := by
  have eq := same _ _ (covered.field i 1 (by omega)) (safe.field i 1 (by omega))
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- Protected code disjoint from the scratch area remains mapped. -/
theorem Outside.mapped {code : Array (BitVec 8)} (keep : Outside protect a n m out)
    (safe : Span protect p code.size) (apart : DisjointRead a n p code.size)
    (valid : Text.Mapped p code m) : Text.Mapped p code out :=
  fun i hi => (keep.byte safe apart hi).trans (valid i hi)

/-- A store within a protected area leaves the new string intact. -/
theorem MadeString.framed (made : MadeString protect readable m heap parts ptr len)
    (writes : Framed heap tmp a n) (localArea : Span protect a n) :
    MadeString protect readable m tmp parts ptr len :=
  ⟨made.1, made.2.1, (stringBytes_framed writes (made.1.apart localArea)).trans made.2.2⟩

/-- The converted object holds the concatenation from the first call. -/
theorem MadeString.packed (made : MadeString protect readable m tmp parts ptr len)
    (boxed : Boxed protect readable tmp out obj ptr len) :
    PackedError protect readable out obj (message m parts) :=
  ⟨ptr, len, boxed.1, made.1, boxed.2.2.2.1, boxed.2.2.2.2.trans made.2.2⟩

/-- Writing the interface inside the protected receiver leaves the
allocated error and description intact. -/
theorem PackedError.publish (value : PackedError protect readable m obj msg)
    (safe : Span protect a 88) (tab : Word) :
    PackedError protect readable (setError m a tab obj) obj msg := by
  obtain ⟨ptr, len, storage, data, fields, contents⟩ := value
  have writes := setError_framed m a tab obj
  exact ⟨ptr, len, storage, data, fields.framed writes (storage.apart safe),
    (stringBytes_framed writes (data.apart safe)).trans contents⟩

end BtcLean.Impl.ISA.Tokenizer
