import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadRange

/-!
  # The RV64 copy source at the signature builder

  The interpreter owns the signature vector separately from all
  builder stack slots. Its bytes and extent persist through the header.

  Checked claims:
  * The first item supplies the original bytes and load permissions.
  * The header path preserves the caller's stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifySequenceFixture (kept live)
open VerifyWitness (sp)
open Eval.Payload.Sequence (Store)
open Core.SequencePool (reader)

variable [room : StackRoom (BitVec 64)]

/-- The original vector is a nonempty readable signature range,
disjoint from every low live region. -/
structure PayloadInput (m : Memory) (ptr : Word) (signature : List UInt8) : Prop where
  /-- The first token supplied data. -/
  pos : 0 < signature.length
  /-- Every payload byte can be loaded. -/
  read : Span permissions.readable ptr signature.length
  /-- The vector in memory holds exactly the first token. -/
  source : Core.ScriptRange m ptr (ptr + word signature.length) signature
  /-- The caller's low memory, including the script object, avoids this vector. -/
  apart : ∀ a k, Span live a k → DisjointRead a k ptr signature.length

/-- The actual interpreter stack supplies all source obligations for
the copy, without taking the source bytes as an extra assumption. -/
theorem payloadInput (store : SignatureStore m signature key ptr address array)
    (bound : signature.length ≤ 520) : PayloadInput m ptr signature := by
  obtain ⟨contents, owned, _⟩ := store.contents
  have pos := store.signed
  have fresh := owned.fresh (ptr := ptr) (by simp) pos
  have fits := fresh.2.2.2.1
  refine ⟨pos, fresh.1.2.1, ⟨?_, by omega, contents.head.2⟩, ?_⟩
  · rw [BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : signature.length < 2 ^ 64), Nat.mod_eq_of_lt fits]
  exact fun _ _ span => (fresh.apart span).flip

omit room in
/-- The checked builder prologue already had the same guard as
the first insertion call. -/
theorem AtInsert.entryGuard (h : AtInsert signature array b z) :
    readLE b.mem 0x6028 8 = 0xc0ffee :=
  (h.frame _ _ (away (by decide))).symm.trans h.guards.2

variable [supplied : Core.CallerMemory (BitVec 64)]

omit room in
/-- The whole header path keeps the live guard for the epilogue. -/
theorem AtHeader.guard (h : AtHeader script signature array b y u)
    (entered : AtInsert signature array b z) : readLE u.mem 0x6028 8 = 0xc0ffee :=
  (h.reads _ _ (away (by decide)) (away (by decide))).trans entered.entryGuard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
