import BtcLean.Crypto.Collision
import BtcLean.Crypto.Hash256
import BtcLean.Crypto.Secp256k1.Ecdsa
import BtcLean.Crypto.Secp256k1.Schnorr

/-!
  # The signature cache

  Bitcoin Core remembers signatures that it has verified
  (`src/script/sigcache.cpp`, v28.0). The cache does not store a signature
  itself. It stores the SHA-256 hash of a random 32-byte nonce, a padding
  block that separates ECDSA from Schnorr, the signature hash, the public
  key and the signature. `SignatureCache` is the cache as a reader sees
  it: the nonce and the set of entries that a lookup finds.

  `Honest` says where the entries come from. A log lists the inputs of the
  valid signatures that were stored. Every entry is the digest of an input in
  the log, or it is the zero entry, which fills the unused places of the table
  in Core. A lookup for an invalid signature then succeeds only if the digest
  of its input is zero or is the digest of another input in the log.
  `Mistaken` names this event. Both inputs are given, so a mere proof that
  SHA-256 has collisions does not show it.

  Checked claims:
  * `ecdsaInput_inj`, `schnorrInput_inj`, `inputs_ne`: the hashed bytes
    determine the kind, the signature hash, the key and the signature.
  * `stores_ecdsa`, `stores_schnorr`: an entry may be stored exactly if its
    signature is valid, unless its input is mistaken for another one.
  * `Honest.ecdsa`, `Honest.schnorr`: an entry found in an honest cache
    belongs to a valid signature, or its input is mistaken for another one.
-/

namespace BtcLean.Script

open BtcLean.Secp256k1

/-- `CPubKey::IsValid`: the key has the length that its first byte
announces. -/
def hasKeyLength : List UInt8 → Bool
  | [] => false
  | tag :: rest => rest.length + 1 ==
      if tag = 2 ∨ tag = 3 then 33 else if tag = 4 ∨ tag = 6 ∨ tag = 7 then 65 else 0

/-- The signature cache as a reader sees it. -/
structure SignatureCache where
  /-- The random bytes at the start of every hashed input. -/
  nonce : Vector UInt8 32
  /-- A lookup finds this entry. -/
  known : List UInt8 → Bool

namespace SignatureCache

/-- The hashed bytes for a kind of signature: the nonce, the kind followed by
31 zero bytes, the signature hash, the key and the signature. -/
def input (cache : SignatureCache) (kind : UInt8) (sighash key sig : List UInt8) : List UInt8 :=
  cache.nonce.toList ++ kind :: List.replicate 31 0 ++ sighash ++ key ++ sig

/-- The entry of an ECDSA signature, without its hash-type byte. The kind is
the letter `E`. -/
def ecdsaEntry (cache : SignatureCache) (sighash key sig : List UInt8) : List UInt8 :=
  Sha256.sha256 (cache.input 0x45 sighash key sig)

/-- The entry of a Schnorr signature of 64 bytes. The kind is the letter
`S`. -/
def schnorrEntry (cache : SignatureCache) (sighash key sig : List UInt8) : List UInt8 :=
  Sha256.sha256 (cache.input 0x53 sighash key sig)

/-- The entry in a place of the table that holds no signature. -/
def zeroEntry : List UInt8 := List.replicate 32 0

/-- These bytes are the hashed input of a valid signature of either kind. -/
def ValidInput (cache : SignatureCache) (input : List UInt8) : Prop :=
  ∃ (sighash : Hash256) (key sig : List UInt8),
    (input = cache.input 0x45 sighash.bytes key sig ∧
      Ecdsa.verifyEncoded false key sig sighash.bytes = true) ∨
    (input = cache.input 0x53 sighash.bytes key sig ∧
      Schnorr.verify key sighash.bytes sig = true)

/-- The entry may be in a cache that stored only valid signatures whose inputs
satisfy `log`. It is the zero entry or the digest of such an input. -/
def Stores (cache : SignatureCache) (log : List UInt8 → Prop) (entry : List UInt8) : Prop :=
  entry = zeroEntry ∨ ∃ input, log input ∧ cache.ValidInput input ∧ entry = Sha256.sha256 input

/-- The digest of this input is the zero entry or the digest of a different
input that satisfies `log`. -/
def Confused (log : List UInt8 → Prop) (input : List UInt8) : Prop :=
  Sha256.sha256 input = zeroEntry ∨ ∃ other, log other ∧ Collision Sha256.sha256 input other

/-- Every entry is the digest of a valid signature's input in the log, or it is
the zero entry. -/
def Honest (cache : SignatureCache) (log : List (List UInt8)) : Prop :=
  ∀ entry, cache.known entry = true → cache.Stores (· ∈ log) entry

/-- The digest of this input is the zero entry or the digest of a different
input in the log. -/
abbrev Mistaken (log : List (List UInt8)) : List UInt8 → Prop := Confused (· ∈ log)

variable {cache : SignatureCache} {kind kind' : UInt8} {h h' : Hash256}
  {key key' sig sig' : List UInt8} {log : List (List UInt8)}
  {past : List UInt8 → Prop}

/-- Equal inputs have the same kind and signature hash, and the same bytes
follow. -/
private theorem input_inj
    (same : cache.input kind h.bytes key sig = cache.input kind' h'.bytes key' sig') :
    kind = kind' ∧ h = h' ∧ key ++ sig = key' ++ sig' := by
  simp only [input, List.append_assoc, List.append_cancel_left_eq, List.cons_append,
    List.cons.injEq] at same
  obtain ⟨first, rest⟩ := same
  have parts := List.append_inj rest (by rw [h.2, h'.2])
  exact ⟨first, Subtype.ext parts.1, parts.2⟩

/-- A key of the announced length ends where the signature begins. -/
private theorem key_inj (one : hasKeyLength key = true) (two : hasKeyLength key' = true)
    (same : key ++ sig = key' ++ sig') : key = key' ∧ sig = sig' := by
  cases key with
  | nil => simp [hasKeyLength] at one
  | cons tag rest =>
    cases key' with
    | nil => simp [hasKeyLength] at two
    | cons tag' rest' =>
      have head := (List.cons.inj same).1
      subst head
      simp only [hasKeyLength, beq_iff_eq] at one two
      exact List.append_inj same (by simp only [List.length_cons]; omega)

/-- The input of an ECDSA signature determines all three parts. -/
theorem ecdsaInput_inj (one : hasKeyLength key = true) (two : hasKeyLength key' = true)
    (same : cache.input kind h.bytes key sig = cache.input kind h'.bytes key' sig') :
    h = h' ∧ key = key' ∧ sig = sig' :=
  have parts := input_inj same
  ⟨parts.2.1, key_inj one two parts.2.2⟩

/-- So does the input of a Schnorr signature. -/
theorem schnorrInput_inj (one : key.length = 32) (two : key'.length = 32)
    (same : cache.input kind h.bytes key sig = cache.input kind h'.bytes key' sig') :
    h = h' ∧ key = key' ∧ sig = sig' :=
  have parts := input_inj same
  ⟨parts.2.1, List.append_inj parts.2.2 (by omega)⟩

/-- The two kinds never have the same input. -/
theorem inputs_ne (kinds : kind ≠ kind') :
    cache.input kind h.bytes key sig ≠ cache.input kind' h'.bytes key' sig' :=
  fun same => kinds (input_inj same).1

/-- A parsed key has the length that its first byte announces. -/
theorem hasKeyLength_of_parse {point : Point} (ok : parseSec1 key = some point) :
    hasKeyLength key = true := by
  cases key with
  | nil => simp [parseSec1] at ok
  | cons tag rest =>
    rw [parseSec1] at ok
    rw [hasKeyLength, beq_iff_eq]
    by_cases short : rest.length = 32 ∧ (tag = 2 ∨ tag = 3)
    · rw [ite_eq_left short.2, short.1]
    rw [ite_eq_right short] at ok
    by_cases long : rest.length = 64 ∧ (tag = 4 ∨ tag = 6 ∨ tag = 7)
    · rw [long.1]
      rcases long.2 with rfl | rfl | rfl <;> decide
    rw [ite_eq_right long] at ok
    contradiction

/-- A valid ECDSA signature has such a key. -/
theorem hasKeyLength_of_verify
    (ok : Ecdsa.verifyEncoded false key sig h.bytes = true) : hasKeyLength key = true := by
  unfold Ecdsa.verifyEncoded at ok
  rw [ite_eq_left h.2] at ok
  cases parsed : parseSec1 key with
  | none => simp [parsed] at ok
  | some point => exact hasKeyLength_of_parse parsed

/-- A stored ECDSA entry belongs to a valid signature, unless its input is
mistaken for another one. -/
theorem Stores.ecdsa (has : cache.Stores past (cache.ecdsaEntry h.bytes key sig))
    (shape : hasKeyLength key = true) :
    Ecdsa.verifyEncoded false key sig h.bytes = true ∨
      Confused past (cache.input 0x45 h.bytes key sig) := by
  obtain zero | ⟨other, mem, ⟨h', key', sig', ⟨rfl, ok⟩ | ⟨rfl, -⟩⟩, entry⟩ := has
  · exact .inr (.inl zero)
  · by_cases same : cache.input 0x45 h.bytes key sig = cache.input 0x45 h'.bytes key' sig'
    · obtain ⟨rfl, rfl, rfl⟩ := ecdsaInput_inj shape (hasKeyLength_of_verify ok) same
      exact .inl ok
    · exact .inr (.inr ⟨_, mem, same, entry⟩)
  · exact .inr (.inr ⟨_, mem, inputs_ne (by decide), entry⟩)

/-- The same for a Schnorr entry. -/
theorem Stores.schnorr (has : cache.Stores past (cache.schnorrEntry h.bytes key sig))
    (size : key.length = 32) :
    Schnorr.verify key h.bytes sig = true ∨
      Confused past (cache.input 0x53 h.bytes key sig) := by
  obtain zero | ⟨other, mem, ⟨h', key', sig', ⟨rfl, -⟩ | ⟨rfl, ok⟩⟩, entry⟩ := has
  · exact .inr (.inl zero)
  · exact .inr (.inr ⟨_, mem, inputs_ne (by decide), entry⟩)
  · by_cases same : cache.input 0x53 h.bytes key sig = cache.input 0x53 h'.bytes key' sig'
    · have size' : key'.length = 32 := by
        by_contra long
        rw [Schnorr.verify, ite_eq_right (fun both => long both.1)] at ok
        contradiction
      obtain ⟨rfl, rfl, rfl⟩ := schnorrInput_inj size size' same
      exact .inl ok
    · exact .inr (.inr ⟨_, mem, same, entry⟩)

/-- For an ECDSA input in the log that is not mistaken, the entry may be stored
exactly if the signature is valid. -/
theorem stores_ecdsa (mem : past (cache.input 0x45 h.bytes key sig))
    (shape : hasKeyLength key = true)
    (clear : ¬Confused past (cache.input 0x45 h.bytes key sig)) :
    cache.Stores past (cache.ecdsaEntry h.bytes key sig) ↔
      Ecdsa.verifyEncoded false key sig h.bytes = true :=
  ⟨fun has => (has.ecdsa shape).resolve_right clear, fun ok =>
    .inr ⟨_, mem, ⟨h, key, sig, .inl ⟨rfl, ok⟩⟩, rfl⟩⟩

/-- The same for a Schnorr input. -/
theorem stores_schnorr (mem : past (cache.input 0x53 h.bytes key sig)) (size : key.length = 32)
    (clear : ¬Confused past (cache.input 0x53 h.bytes key sig)) :
    cache.Stores past (cache.schnorrEntry h.bytes key sig) ↔
      Schnorr.verify key h.bytes sig = true :=
  ⟨fun has => (has.schnorr size).resolve_right clear, fun ok =>
    .inr ⟨_, mem, ⟨h, key, sig, .inr ⟨rfl, ok⟩⟩, rfl⟩⟩

/-- A longer log allows more entries. -/
theorem Stores.mono {more : List UInt8 → Prop} {entry : List UInt8}
    (has : cache.Stores past entry) (le : ∀ input, past input → more input) :
    cache.Stores more entry :=
  has.imp_right fun ⟨input, mem, valid, eq⟩ => ⟨input, le input mem, valid, eq⟩

/-- An ECDSA entry of an honest cache belongs to a valid signature, unless its
input is mistaken for another one. -/
theorem Honest.ecdsa (honest : cache.Honest log) (shape : hasKeyLength key = true)
    (found : cache.known (cache.ecdsaEntry h.bytes key sig) = true) :
    Ecdsa.verifyEncoded false key sig h.bytes = true ∨
      Mistaken log (cache.input 0x45 h.bytes key sig) :=
  (honest _ found).ecdsa shape

/-- The same for a Schnorr entry. -/
theorem Honest.schnorr (honest : cache.Honest log) (size : key.length = 32)
    (found : cache.known (cache.schnorrEntry h.bytes key sig) = true) :
    Schnorr.verify key h.bytes sig = true ∨
      Mistaken log (cache.input 0x53 h.bytes key sig) :=
  (honest _ found).schnorr size

end SignatureCache

end BtcLean.Script
