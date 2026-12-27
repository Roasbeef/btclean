import BtcLean.Impl.ISA.X86.EcdsaAnswer
import BtcLean.Impl.ISA.X86.SchnorrAnswer
import BtcLean.Impl.ISA.LibraryJoin
import BtcLean.Impl.ISA.Visits

/-!
  # The signatures that a run checks on x86-64

  A run calls the two caching verifiers. Each call names a signature hash, a
  key and a signature. The verifier hashes them into the entry of the cache.

  Checked claims:
  * The registers and the memory at a call give the hashed bytes.
  * The contracts of the two verifiers can join each library that has no
    function at their entries.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache hasKeyLength)
open CacheVerifySchnorr (schnorrAnswers schnorrAnswers_live)
open Core (CacheSeat keyBytes vectorBytes keyBytes_eq vectorBytes_eq)
open ShaReply (argument)

/-- The bytes that a caching verifier hashes for the call at `t`. A state that
is not such a call has none. -/
def asked (cache : SignatureCache) (t : State) : Option (List UInt8) :=
  if t.pc = CacheVerifyEcdsa.here then
    some (cache.input 0x45 (argument t.mem (t.regs 1) 32#64) (keyBytes t.mem (t.regs 2))
      (vectorBytes t.mem (t.regs 6)))
  else if t.pc = CacheVerifySchnorr.here then
    some (cache.input 0x53 (argument t.mem (t.regs 8) 32#64) (argument t.mem (t.regs 1) 32#64)
      (argument t.mem (t.regs 6) 64#64))
  else none

/-- The hashed bytes of an earlier signature in the log, or of a signature that
the run from `s` checks. -/
def Reached (p : Permissions) (lib : Library) (cache : SignatureCache) (log : List (List UInt8))
    (s : State) (input : List UInt8) : Prop :=
  input ∈ log ∨ ∃ t, Visits (CheckedStep p) lib s t ∧ asked cache t = some input

/-- No function of the library starts at the entry of a caching verifier. -/
def Other (outer : Library) : Prop :=
  ∀ s, outer.ready s → s.pc ≠ CacheVerifyEcdsa.here ∧ s.pc ≠ CacheVerifySchnorr.here

/-- The library with the contracts of the two caching verifiers. -/
def withVerifiers (p : Permissions) (H : Heap (Data p)) (place : Word) (cache : SignatureCache)
    (outer : Library) : Library :=
  outer.join ((ecdsaAnswers p H place cache).join (schnorrAnswers p place cache))

variable {p : Permissions} {H : Heap (Data p)} {place sp this vec data pub hash : Word}
  {cache : SignatureCache} {outer part : Library} {s t : State} {seat : CacheSeat}
  {digest key sig : List UInt8}

/-- A call of the ECDSA verifier starts at its entry. -/
theorem ecdsa_pc (ready : (ecdsaAnswers p H place cache).ready t) :
    t.pc = CacheVerifyEcdsa.here := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, c⟩ := ready
  exact c.request.pc

/-- A call of the Schnorr verifier starts at its entry. -/
theorem schnorr_pc (ready : (schnorrAnswers p place cache).ready t) :
    t.pc = CacheVerifySchnorr.here := by
  obtain ⟨_, _, _, _, _, _, _, _, r, -⟩ := ready
  exact r.pc

/-- The library still includes its other functions. -/
theorem withVerifiers_outer (other : Other outer) (cover : outer.Covers part) :
    (withVerifiers p H place cache outer).Covers part :=
  Library.join_left cover fun s ready both => both.elim
    (fun one => (other s (cover s ready).1).1 (ecdsa_pc one))
    fun two => (other s (cover s ready).1).2 (schnorr_pc two)

/-- It includes the ECDSA verifier. -/
theorem withVerifiers_ecdsa (other : Other outer) :
    (withVerifiers p H place cache outer).Covers (ecdsaAnswers p H place cache) :=
  Library.join_right (Library.join_left (.refl fun s _ => ecdsaAnswers_live p H place cache s)
    fun s one two => absurd ((ecdsa_pc one).symm.trans (schnorr_pc two)) (by decide))
    fun s ready out => (other s out).1 (ecdsa_pc ready)

/-- It includes the Schnorr verifier. -/
theorem withVerifiers_schnorr (other : Other outer) :
    (withVerifiers p H place cache outer).Covers (schnorrAnswers p place cache) :=
  Library.join_right (Library.join_right (.refl fun s _ => schnorrAnswers_live p place cache s)
    fun s two one => absurd ((ecdsa_pc one).symm.trans (schnorr_pc two)) (by decide))
    fun s ready out => (other s out).2 (schnorr_pc ready)

/-- The bytes at a call of the ECDSA verifier. -/
theorem asked_ecdsa (shape : Spend.HasKeyShape key)
    (r : CacheVerifyEcdsa.Request p sp t seat cache this vec data pub hash digest key sig) :
    asked cache t = some (cache.input 0x45 digest key sig) := by
  rw [asked, ite_eq_left r.pc, r.keyArg, r.vecArg, r.hashArg, keyBytes_eq shape r.keyBytes,
    vectorBytes_eq r.first r.last r.sigBytes, r.hashBytes]

/-- The bytes at a call of the Schnorr verifier. -/
theorem asked_schnorr (size : sig.length = 64)
    (r : CacheVerifySchnorr.Request p sp t seat cache this data pub hash digest key sig) :
    asked cache t = some (cache.input 0x53 digest key sig) := by
  have bytes := r.sigBytes
  rw [size] at bytes
  rw [asked, ite_eq_right (by rw [r.pc]; decide), ite_eq_left r.pc, r.keyArg, r.sigArg, r.hashArg,
    r.keyBytes, r.hashBytes]
  exact congrArg _ (congrArg _ bytes)

end BtcLean.Impl.ISA.X86.CheckSig
