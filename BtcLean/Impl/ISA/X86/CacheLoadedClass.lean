import BtcLean.Impl.ISA.X86.CheckSigVerifierClass
import BtcLean.Impl.ISA.X86.TapSpendLoadedMemory

/-!
  # The class of the checker in the concrete memory on x86-64

  The caller's memory has a checker of the generic class, or one with a
  signature cache if the context has a cache.

  Checked claims:
  * `cacheCode`: the functions of the caching checker are there after the
    loader has run.
  * `methodsAt`, `timelocksAt`: the tables of both classes name the functions
    of the generic class for the signature checks and the timelocks.
  * `ecdsaClass`, `schnorrClass`: the checker of the caller belongs to the
    class with a cache exactly if the context has one.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.WitnessLoader (checkerAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Script (CheckContext SignatureCache)
open CheckSig (CacheHeld EcdsaClass VerifierClass)
open Interpreter (TimelockMethods)
open Verify.SequencePool (permissions executable imageIndex readable)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {empty : Bool}
  {sig pk : List UInt8} {items : List (List UInt8)} {ctx : CheckContext} {coin : Coin}

/-- The memory of the caller for a Taproot spend. -/
abbrev tapMemory (ctx : CheckContext) (coin : Coin) (items : List (List UInt8)) (empty : Bool)
    (sig pk : List UInt8) : Memory :=
  memory (carried (revealed ctx coin items)) empty sig pk

/-- The services that hash and copy. -/
theorem hashServices (small : pk.length ≤ 10000) (k : CoreSha.Service) :
    Mapped k.base k.code (tapMemory ctx coin items empty sig pk) ∧
      UserSpan permissions.executable k.base k.code.size := by
  have listed : (Verify.SequencePool.parts pk)[imageIndex k.base]? =
      some (.image k.base k.code) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> exact executable (by decide +kernel) (by decide +kernel)

/-- The functions that a checker with a cache runs. -/
theorem cacheCode (small : pk.length ≤ 10000) (k : CacheCode) :
    Mapped k.base k.code (tapMemory ctx coin items empty sig pk) ∧
      UserSpan permissions.executable k.base k.code.size := by
  have own (listed : k ∈ cacheCodes)
      (ok : 0x50000 ≤ k.base.toNat ∧ k.base.toNat + k.code.size ≤ 0xc00000) :
      Mapped k.base k.code (tapMemory ctx coin items empty sig pk) ∧
        UserSpan permissions.executable k.base k.code.size :=
    ⟨cachingInstalled small _ (List.mem_append_left _ (List.mem_map_of_mem listed)),
      executable ok.1 ok.2⟩
  cases k with
  | service k => exact hashServices small k
  | ecdsaBase => exact helper small .verifier
  | _ => exact own (by simp [cacheCodes]) (by decide +kernel)

/-- The library answers the lookups in the cache of the checker, if it has
one. -/
def LooksUp (lib : Library) (seen : Option SignatureCache) : Prop :=
  ∀ cache, seen = some cache → lib.Covers (CacheGet.library permissions seat cache.known)

/-- A checker without a cache needs no lookups. -/
theorem looksUp_none : LooksUp lib none := fun _ some => absurd some (by simp)

/-- The checker and the cache of the caller. -/
private theorem cacheHeld {cache : SignatureCache} (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory ctx coin items empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (lookup : LooksUp lib ctx.cache)
    (some : ctx.cache = some cache) :
    CacheHeld permissions H lib stack (tapMemory ctx coin items empty sig pk) checkerAt seat
      cache :=
  have ready := revealedCache (coin := coin) (items := items) (empty := empty) (sig := sig) small
    some
  { linked := cacheCode small
    sha := sha
    lookup := lookup cache some
    object := foreign held (by decide) (by decide)
    store := ready.store
    place := ready.place
    contexts := foreign held (by decide) (by decide)
    salted := ready.salted
    stored := fun _ mem => absurd mem List.not_mem_nil
    table := fun _ mem => absurd mem List.not_mem_nil
    idle := fun _ mem => absurd mem List.not_mem_nil
    hidden := Heap.private_nil }

/-- Both tables name the signature checks of the generic class. -/
theorem methodsAt (small : pk.length ≤ 10000) :
    readLE (tapMemory ctx coin items empty sig pk) (methodsOf ctx.cache) 8 =
        coreAMD64CheckECDSASignatureBase ∧
      readLE (tapMemory ctx coin items empty sig pk) (methodsOf ctx.cache + 8#64) 8 =
        coreAMD64CheckSchnorrSignatureBase := by
  cases ctx.cache with
  | none =>
    exact ⟨field (a := coreAMD64TransactionCheckerSlot)
        (j := imageIndex coreAMD64TransactionCheckerSlot) small rfl (by decide),
      (tapField small (List.mem_of_getElem? (i := 13) rfl)).trans (by decide)⟩
  | some cache =>
    exact ⟨(cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot)
        (Segment.listed (i := 6) rfl),
      (cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 8#64)
        (Segment.listed (i := 7) rfl)⟩

/-- Both tables name the timelock checks of the generic class. -/
theorem timelocksAt (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory ctx coin items empty sig pk)) :
    TimelockMethods permissions H stack (tapMemory ctx coin items empty sig pk)
      (methodsOf ctx.cache) := by
  cases ctx.cache with
  | none => exact timelocks small held
  | some cache =>
    change TimelockMethods permissions H stack _ coreAMD64CachingCheckerSlot
    exact {
      lockTime := (cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 16#64)
        (Segment.listed (i := 8) rfl)
      sequence := (cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 24#64)
        (Segment.listed (i := 9) rfl)
      read := readable (by decide)
      own := held.owned (by decide)
      away := apart (.inr (by decide)) (by decide) }

/-- The class of the caller's checker for ECDSA signatures. -/
theorem ecdsaClass (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory ctx coin items empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (lookup : LooksUp lib ctx.cache) :
    EcdsaClass permissions H lib stack (tapMemory ctx coin items empty sig pk) checkerAt
      (methodsOf ctx.cache) ctx.cache := by
  cases seen : ctx.cache with
  | none =>
    exact .generic rfl (field (a := coreAMD64TransactionCheckerSlot + 48#64)
      (j := imageIndex (coreAMD64TransactionCheckerSlot + 48)) small rfl (by decide))
  | some cache =>
    exact ⟨[], .caching cache seat rfl rfl
      ((cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 48#64)
        (Segment.listed (i := 10) rfl))
      (cacheHeld small held sha lookup seen)⟩

/-- The class of the caller's checker for Schnorr signatures. -/
theorem schnorrClass (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory ctx coin items empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (lookup : LooksUp lib ctx.cache) :
    VerifierClass permissions H lib stack (tapMemory ctx coin items empty sig pk) checkerAt
      (readLE (tapMemory ctx coin items empty sig pk) (methodsOf ctx.cache + 56#64) 8)
      coreAMD64VerifySchnorrSignatureBase coreAMD64CachingVerifySchnorrSignatureBase ctx.cache
      [] := by
  cases seen : ctx.cache with
  | none =>
    exact .generic rfl rfl
      ((tapField small (List.mem_of_getElem? (i := 14) rfl)).trans (by decide))
  | some cache =>
    exact .caching cache seat rfl rfl
      ((cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 56#64)
        (Segment.listed (i := 11) rfl))
      (cacheHeld small held sha lookup seen)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
