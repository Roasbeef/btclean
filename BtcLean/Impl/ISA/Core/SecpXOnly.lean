import BtcLean.Crypto.Secp256k1.Schnorr
import BtcLean.Impl.ISA.Core.SecpObjects
import BtcLean.Script.Taproot.Tweak

/-!
  # The replies of libsecp256k1 for x-only public keys

  Core parses a 32-byte key and passes the parsed object to the BIP340
  verifier or to the check of a Taproot tweak. The parsed object has the
  same type and layout as the one of the ECDSA functions. The contracts
  use the independent curve specification and mention no Script result.

  Checked claims:
  * The parser and the verifier together give the BIP340 verdict on the
    bytes of the key.
  * The parser and the tweak check together compare the output key and its
    parity with those of BIP341.
-/

namespace BtcLean.Impl.ISA.Core.SecpParse

open BtcLean.Script.Taproot (tapTweak tweakPubKey)
open BtcLean.Secp256k1

/-- The parser returns one when the key lifts to a point and zero otherwise. -/
def xonlyCode (key : List UInt8) : Nat := if (parseXOnly key).isSome then 1 else 0

/-- A successful parse writes the object for the lifted point. A failed
parse clears the output object. -/
def xonlyOutput (encode : Point → Vector UInt8 64) (key : List UInt8) : List UInt8 :=
  match parseXOnly key with
  | none => zero
  | some point => (encode point).toList

/-- The code and the entire output object belong to the same key. -/
def XOnlyResult (encode : Point → Vector UInt8 64) (key : List UInt8) (code : Nat)
    (output : List UInt8) : Prop :=
  code = xonlyCode key ∧ output = xonlyOutput encode key

/-- The BIP340 verifier reads the object of a parsed key, the message and
the 64 bytes of the signature. -/
def SchnorrResult (encode : Point → Vector UInt8 64) (object msg sig : List UInt8)
    (code : Nat) : Prop :=
  ∃ key point, parseXOnly key = some point ∧ object = (encode point).toList ∧
    code = if Schnorr.verify key msg sig then 1 else 0

/-- Whether the point plus the tweak times the generator has the given x
coordinate and parity. -/
def tweaks (point : Point) (tweak out : List UInt8) (odd : Bool) : Bool :=
  if natOfBytes tweak < groupOrder then
    match Point.add point (Point.smul (natOfBytes tweak) Point.generator) with
    | .infinity => false
    | .affine x y => bytesOfNat 32 x == out && (y % 2 == 1) == odd
  else false

/-- The tweak check reads the object of a parsed key, the tweak and the
expected key with its parity. -/
def TweakResult (encode : Point → Vector UInt8 64) (object tweak out : List UInt8) (odd : Bool)
    (code : Nat) : Prop :=
  ∃ key point, parseXOnly key = some point ∧ object = (encode point).toList ∧
    code = if tweaks point tweak out odd then 1 else 0

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key other input object msg body tweak out output root : List UInt8} {point : Point}
  {code : Nat} {odd : Bool}

/-- The parser fills a 64-byte object on both branches. -/
theorem xonlyOutput_length (encode : Point → Vector UInt8 64) (key : List UInt8) :
    (xonlyOutput encode key).length = 64 := by
  unfold xonlyOutput
  split <;> simp [zero]

/-- A lifted point lies on the curve. -/
theorem parseXOnly_onCurve (h : parseXOnly key = some point) : point.OnCurve := by
  unfold parseXOnly at h
  split at h
  · exact liftX_onCurve h
  · cases h

/-- A key that does not lift verifies nothing. -/
theorem verify_eq_false (h : parseXOnly key = none) (msg body : List UInt8) :
    Schnorr.verify key msg body = false := by
  unfold parseXOnly at h
  unfold Schnorr.verify
  split at h
  · simp only [h, ite_self]
  · next size => simp [size]

/-- The verdict depends on the key only through its point. -/
theorem verify_eq (one : parseXOnly key = some point) (two : parseXOnly other = some point)
    (msg body : List UInt8) : Schnorr.verify key msg body = Schnorr.verify other msg body := by
  unfold parseXOnly at one two
  unfold Schnorr.verify
  split at one
  · next size =>
    split at two
    · next size' => simp only [size, size', one, two]
    · cases two
  · cases one

/-- The parser rejects exactly the keys that do not lift. -/
theorem XOnlyResult.zero_iff (h : XOnlyResult encode key code output) :
    code = 0 ↔ parseXOnly key = none := by
  rw [h.1, xonlyCode]
  cases parseXOnly key <;> simp

/-- The object of a good key represents its point. -/
theorem XOnlyResult.represents (h : XOnlyResult encode key code output)
    (at_ : parseXOnly key = some point) : output = (encode point).toList := by
  rw [h.2, xonlyOutput, at_]

private theorem same_point (rep : Faithful encode sig) (one : parseXOnly key = some point)
    {q : Point} (two : parseXOnly other = some q)
    (eq : (encode point).toList = (encode q).toList) : point = q :=
  rep.2.1 _ _ (parseXOnly_onCurve one) (parseXOnly_onCurve two) eq

/-- After a parse of the key the verifier returns the BIP340 verdict. -/
theorem SchnorrResult.agrees (h : SchnorrResult encode object msg body code)
    (rep : Faithful encode sig) (at_ : parseXOnly key = some point)
    (obj : object = (encode point).toList) :
    code = if Schnorr.verify key msg body then 1 else 0 := by
  obtain ⟨other, q, two, same, rfl⟩ := h
  obtain rfl := same_point rep at_ two (obj.symm.trans same)
  rw [verify_eq at_ two]

/-- After a parse of the internal key the check compares the output key and
its parity with those of BIP341. -/
theorem TweakResult.agrees
    (h : TweakResult encode object (tapTweak key root) out odd code)
    (rep : Faithful encode sig) (at_ : parseXOnly key = some point)
    (obj : object = (encode point).toList) :
    code = if tweakPubKey key root = some (odd, out) then 1 else 0 := by
  obtain ⟨other, q, two, same, rfl⟩ := h
  obtain rfl := same_point rep at_ two (obj.symm.trans same)
  congr 1
  unfold tweaks tweakPubKey
  simp only [at_, eq_iff_iff]
  split
  · split
    · next eq => simp [eq]
    · next eq => simp [eq, and_comm]
  · simp

end BtcLean.Impl.ISA.Core.SecpParse
