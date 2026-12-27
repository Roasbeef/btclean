import BtcLean.Impl.ISA.X86.SigCacheDispatch

/-!
  # What the ECDSA callers of CheckSignature need on x86-64

  The callers of CheckSignature in btcd pass the signature cache of the engine.
  `Checks` states, for an ECDSA check, that every call with a cache that `C`
  allows returns the verdict, with `depth` bytes of stack and at most `fee`
  from the heap.

  Without a cache, `Ecdsa.Needs` gives it. With a cache whose hits pass, the
  same needs, memmove and the contracts of the cache give it for more stack and
  heap. A caller proved from `Checks` covers both cases at once.

  Checked claims:
  * Without a cache the needs of the verifier give the contract.
  * With a cache that finds only checks that pass, they give it for 136 bytes
    of stack more than the cache needs, and for two fees of the cache.
-/

namespace BtcLean.Impl.ISA.X86.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Ecdsa (Record verdict checkSignature_run)

/-- The ECDSA record at `a` names its signature again as the one for the
cache. -/
def Mirrors (m : Memory) (a : Word) : Prop :=
  readLE m (a + word 56) 8 = readLE m (a + word 32) 8 ∧
    readLE m (a + word 64) 8 = readLE m (a + word 40) 8 ∧
    readLE m (a + word 72) 8 = readLE m (a + word 48) 8

/-- CheckSignature, entered with a cache that `C` allows and an ECDSA record,
returns the verdict. With a cache the record names its signature again as the
one for the cache, and the key does not have 32 bytes. It has `depth` bytes of
stack, takes at most `fee` from the heap and writes only its argument slots. -/
def Checks (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) (I : Word → Prop)
    (start : Memory) (C : Word → Prop) : Prop :=
  ∀ (s : State) (a : Word) (key der msg : List UInt8),
    GoEnter p H depth 24 btcdAMD64CheckSignatureBase btcdAMD64CheckSignature I start s →
    C (s.regs 0) → s.regs 3 = a → Record p H ⟨s.regs 4, depth, 24⟩ s.mem a key der msg →
    (s.regs 0 ≠ 0 → Mirrors s.mem a ∧ key.length ≠ 32) →
    msg.length = 32 → key.length ≤ 520 → der.length < 520 → fee ≤ H.room s.mem →
    Served p lib (fun t => Back s t ∧ (t.regs 0).truncate 8 = verdict key der msg ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] fee s.mem t.mem) s

variable {p : Permissions} {lib : Library} {H : GoHeap} {d dc fee feeC : Nat}
  {I : Word → Prop} {start : Memory}

/-- Without a cache the needs of the ECDSA verifier give the contract of
CheckSignature for 120 more bytes of stack. -/
theorem checks_nil (needs : Ecdsa.Needs p lib H d fee I start) :
    Checks p lib H (120 + d) fee I start (· = 0) :=
  fun _ _ _ _ _ enter none at_ record _ size few short room =>
    checkSignature_run enter needs le_rfl none at_ record size few short room

/-- With a cache that finds only checks that pass, the needs of the ECDSA
verifier, memmove and the contracts of the cache give the contract of
CheckSignature, for any such cache and also without one. -/
theorem checks_held (needs : Ecdsa.Needs p lib H d fee I start) (copies : Copies p lib H)
    (moveCode : Linked p I start (btcdAMD64MemmoveBase, btcdAMD64Memmove)) :
    Checks p lib H (256 + dc + d) (feeC + fee + feeC) I start (Held p lib H dc feeC I start) :=
  fun _ _ _ _ _ enter cache at_ record mirrors size few short room => by
    rcases cache with none | ⟨nonzero, cache⟩
    · exact (checkSignature_run enter needs (by omega) none at_ record size few short
        (by omega)).bind fun t ⟨back, bit, effect⟩ => .done ⟨back, bit, effect.weaken (by omega)⟩
    obtain ⟨⟨sig0, sig1, sig2⟩, parses⟩ := mirrors nonzero
    exact checkSignature_cached enter needs cache copies moveCode le_rfl rfl nonzero at_ record
      sig0 sig1 sig2 size few short parses room

end BtcLean.Impl.ISA.X86.SigCache
