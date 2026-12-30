import BtcLean.Script.Pq.Wayscript.Message
import BtcLean.Crypto.Shrincs.Scheme
import WaystoneVerify

/-!
  # Wayscript component signatures

  The tag determines the key widths, the fixed part of the signature and
  the price. A hybrid key uses one hash type for all its components. Each
  subsequent verifier signs the preceding digest and signature together.

  Checked claims:
  * `cost_empty` and `cost_unknown` give the two free checks.
  * `p521_iff` relates the P-521 component to libp521's group equation.
-/

namespace BtcLean.Script.Pq.Wayscript

/-- A defined tag selects a nonempty subset of bits 0, 1 and 6. -/
def defined (tag : UInt8) : Bool := tag != 0 && tag &&& 0x43 == tag

private def has (tag mask : UInt8) : Bool := tag &&& mask != 0

private def width (tag : UInt8) (k p q : Nat) : Nat :=
  (if has tag 1 then k else 0) + (if has tag 2 then p else 0) + (if has tag 0x40 then q else 0)

/-- Validation units for an item including its hash type. Signed subtraction
matches the draft even for a short hybrid that subsequently fails framing. -/
def cost (tag : UInt8) (sigSize : Nat) : Int :=
  if sigSize = 0 ∨ defined tag = false then 0 else
  Int.ofNat (width tag 50 131 0) +
    if has tag 0x40 then (sigSize : Int) - 1 - width tag 64 131 0 else 0

/-- An empty signature consumes no validation budget. -/
theorem cost_empty (tag : UInt8) : cost tag 0 = 0 := by simp [cost]

/-- An undefined tag consumes no validation budget at any signature size. -/
theorem cost_unknown {tag : UInt8} (h : defined tag = false) (size : Nat) :
    cost tag size = 0 := by simp [cost, h]

/-- The P-521 component takes the typed public point and compact signature. -/
def verifyP521 (key msg sig : List UInt8) : Bool :=
  P521.Waystone.verify key.toArray msg.toArray sig.toArray

/-- The P-521 check accepts exactly the canonical encodings satisfying the
group equation with the tagged Waystone challenge. -/
theorem p521_iff (key msg sig : List UInt8) :
    verifyP521 key msg sig = true ↔
      P521.Waystone.Accepts P521.Waystone.challenge key.toArray msg.toArray sig.toArray :=
  P521.Waystone.verify_correct ..

/-- The next component signs a digest of the previous message and signature. -/
def combine (msg sig : List UInt8) : List UInt8 :=
  Secp256k1.taggedHash "TapCombine" (msg ++ sig)

private def components (tag : UInt8) (key msg body : List UInt8) : Bool := Id.run do
  let mut k := key
  let mut m := msg
  let mut s := body
  if has tag 1 then
    unless Secp256k1.Schnorr.verify (k.take 32) m (s.take 64) do return false
    if tag == 1 then return true
    m := combine m (s.take 64)
    k := k.drop 32
    s := s.drop 64
  if has tag 2 then
    unless verifyP521 (k.take 66) m (s.take 131) do return false
    unless has tag 0x40 do return true
    m := combine m (s.take 131)
    k := k.drop 66
    s := s.drop 131
  return Shrincs.shrincsVerify m s "bitcoin0".toUTF8.data.toList k

/-- Check a nonempty signature after charging its cost. Unknown tags succeed
without parsing a hash type or using any component verifier. -/
def verifySignature (ctx : SpendContext) (pathHash sig key : List UInt8)
    (pos : UInt32) : Except ScriptError Unit := do
  let tag :: data := key | .error .pubkeyType
  unless defined tag do return ()
  unless data.length == width tag 32 66 48 do throw .pubkeyType
  let some ht := sig.getLast? | .error .schnorrSigSize
  let some msg := message ctx pathHash key ht pos | .error .schnorrSigHashType
  let body := sig.dropLast
  let fixed := width tag 64 131 0
  if body.length < fixed || (!has tag 0x40 && body.length != fixed) then
    throw .schnorrSigSize
  unless components tag data msg body do throw .schnorrSig

end BtcLean.Script.Pq.Wayscript
