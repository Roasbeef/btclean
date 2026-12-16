import BtcLean.Impl.ISA.Spend.KeyHashParses

/-!
  # Core's two secp256k1 parser replies

  The public key parser binds its result to the SEC1 input. The
  representation of a parsed point is an explicit parameter. The
  compact initializer accepts exactly the all-zero request made
  before lax DER parsing and returns a zero object. This successful
  initialization says nothing about signature validity.

  Checked claims:
  * The public key code and all 64 output bytes are fixed for each
    input and point representation, including a failed parse.
  * Only the all-zero compact request admits an initialization reply.
  * Both inputs to the compact initializer represent zero scalars.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Secp256k1

/-- The initializer and failed key output use the same 64 zero bytes. -/
def zero : List UInt8 := List.replicate 64 0

/-- The public key parser returns one on SEC1 success and zero on failure. -/
def keyCode (key : List UInt8) : Nat := if Spend.keyParses key then 1 else 0

/-- A successful parse writes the opaque object for the parsed point.
A failed parse clears the output object. -/
def keyOutput (encode : Point → Vector UInt8 64) (key : List UInt8) : List UInt8 :=
  match parseSec1 key with
  | none => zero
  | some point => (encode point).toList

/-- The code and the entire output object must match the same SEC1 key. -/
def KeyResult (encode : Point → Vector UInt8 64) (key : List UInt8) (code : Nat)
    (output : List UInt8) : Prop :=
  code = keyCode key ∧ output = keyOutput encode key

/-- The restricted compact initializer accepts exactly 64 zero input
bytes and must report success with a cleared output object. -/
def ZeroResult (input : List UInt8) (code : Nat) (output : List UInt8) : Prop :=
  input = zero ∧ code = 1 ∧ output = zero

variable {encode : Point → Vector UInt8 64} {key input output : List UInt8}
  {point : Point} {code : Nat}

/-- For each SEC1 input, the computed code and object are an admitted reply. -/
theorem keyResult (encode : Point → Vector UInt8 64) (key : List UInt8) :
    KeyResult encode key (keyCode key) (keyOutput encode key) :=
  ⟨rfl, rfl⟩

/-- A failed SEC1 parse requires a zero code and all 64 output bytes cleared. -/
theorem failed (bad : parseSec1 key = none) :
    KeyResult encode key code output ↔ code = 0 ∧ output = zero := by
  simp [KeyResult, keyCode, Spend.keyParses, keyOutput, bad]

/-- The successful reply contains the representation of precisely the parsed point. -/
theorem parsed (ok : parseSec1 key = some point) :
    KeyResult encode key code output ↔ code = 1 ∧ output = (encode point).toList := by
  simp [KeyResult, keyCode, Spend.keyParses, keyOutput, ok]

/-- The public key parser fills a 64-byte object on both branches. -/
theorem keyOutput_length (encode : Point → Vector UInt8 64) (key : List UInt8) :
    (keyOutput encode key).length = 64 := by
  unfold keyOutput
  split <;> simp [zero]

/-- A zero reply code is equivalent to failure of the actual SEC1 input. -/
theorem KeyResult.zero_iff (h : KeyResult encode key code output) :
    code = 0 ↔ parseSec1 key = none := by
  rw [h.1]
  cases parsedKey : parseSec1 key <;> simp [keyCode, Spend.keyParses, parsedKey]

/-- The compact initializer admits the successful zero reply on the exact input. -/
theorem zeroResult : ZeroResult zero 1 zero := ⟨rfl, rfl, rfl⟩

/-- An admitted compact initialization consumes two 32-byte zero scalars,
returns success and writes exactly 64 zero bytes. -/
theorem ZeroResult.scalars (h : ZeroResult input code output) :
    input.length = 64 ∧ natOfBytes (input.take 32) = 0 ∧ natOfBytes (input.drop 32) = 0 ∧
      code = 1 ∧ output = List.replicate 64 0 := by
  rw [h.1, h.2.1, h.2.2]
  decide +kernel

end BtcLean.Impl.ISA.Core.SecpParse
