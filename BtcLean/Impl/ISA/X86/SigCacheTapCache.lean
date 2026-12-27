import BtcLean.Impl.ISA.X86.SigCacheTapChecks

/-!
  # The signature cache of a Taproot caller on x86-64

  btcd's callers of CheckSignature keep a pointer to the signature cache among
  their inputs. A predicate `C` says which caches a caller may hold. Each caller
  adds its own frame to the inputs of its callee, and the memory changes before
  the call. So a caller needs the predicate for more inputs and for later
  memories, and it hands the same fact down. `TapCache` packs such a predicate
  with the contract of CheckSignature for the caches that it allows.

  Checked claims:
  * The facts stay true for more inputs and in every memory that keeps them.
  * Without a cache the Schnorr calls give the contract.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages

/-- The signature cache at `sc` is one that `C` allows for the inputs `I` with
the values of `start`. -/
structure Allowed (p : Permissions) (C : (Word → Prop) → Memory → Word → Prop)
    (I : Word → Prop) (start : Memory) (sc : Word) : Prop where
  /-- It also is one for more inputs, and in every memory that keeps the inputs. -/
  lasts : ∀ (J : Word → Prop) (heap : Memory), (∀ x, I x → J x) →
    (∀ x, I x → heap x = start x) → C J heap sc
  /-- With a cache the code of memmove is linked. -/
  move : sc ≠ 0 → Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)

/-- CheckSignature returns the BIP340 verdict in the frame of the Taproot
verifier with the cache at `sc`, for the inputs `I` with the values of
`start`. -/
def TapCache (p : Permissions) (lib : Library) (H : GoHeap) (D most fee : Nat)
    (I : Word → Prop) (start : Memory) (sc : Word) : Prop :=
  ∃ C, TapChecks p lib H D most fee C ∧ Allowed p C I start sc

variable {p : Permissions} {lib : Library} {H : GoHeap} {D e most fee : Nat}
  {C : (Word → Prop) → Memory → Word → Prop} {I J : Word → Prop} {start heap : Memory}
  {sc : Word}

/-- The cache at its own inputs. -/
theorem Allowed.here (h : Allowed p C I start sc) : C I start sc :=
  h.lasts I start (fun _ => id) fun _ _ => rfl

/-- Linked code stays linked for more inputs and in every memory that keeps the
inputs. -/
theorem linked_now {t : Word × Array (BitVec 8)} (code : Linked p I start t)
    (sub : ∀ x, I x → J x) (same : ∀ x, I x → heap x = start x) : Linked p J heap t :=
  ⟨code.1, code.2.1.mono sub, fun i hi => (same _ (code.2.1.2 i hi)).trans (code.2.2 i hi)⟩

/-- The fact stays true while the inputs do, also with more inputs. -/
theorem Allowed.now (h : Allowed p C I start sc) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : Allowed p C J heap sc where
  lasts K later more kept := h.lasts K later (fun x i => more x (sub x i)) fun x i =>
    (kept x (sub x i)).trans (same x i)
  move nonzero := linked_now (h.move nonzero) sub same

/-- An engine without a cache. -/
theorem Allowed.none (bare : ∀ I m, C I m 0) (zero : sc = 0) : Allowed p C I start sc :=
  ⟨fun J heap _ _ => zero ▸ bare J heap, fun nonzero => absurd zero nonzero⟩

/-- The fact stays true while the inputs do, also with more inputs. -/
theorem TapCache.now (h : TapCache p lib H D most fee I start sc) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = start x) : TapCache p lib H D most fee J heap sc :=
  have ⟨C, checks, allowed⟩ := h
  ⟨C, checks, allowed.now sub same⟩

/-- The contract also holds when the frame must have more stack below it. -/
theorem TapCache.deeper {D' : Nat} (h : TapCache p lib H D most fee I start sc) (le : D ≤ D') :
    TapCache p lib H D' most fee I start sc :=
  have ⟨C, checks, allowed⟩ := h
  ⟨C, fun user I S g link s key sig hash D'' a b c frame deep => checks user I S g link s key sig
    hash D'' a b c frame (le.trans deep), allowed⟩

/-- Without a cache the Schnorr calls suffice. -/
theorem TapCache.none (calls : SchnorrCalls p lib H e most fee) (zero : sc = 0) :
    TapCache p lib H (e + 128) most fee I start sc :=
  ⟨fun _ _ sc => sc = 0, tapChecks_nil calls, .none (fun _ _ => rfl) zero⟩

end BtcLean.Impl.ISA.X86.SigCache
