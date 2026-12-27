import BtcLean.Impl.ISA.X86.CacheAnswers
import BtcLean.Impl.ISA.X86.CheckSigVerifierClass
import BtcLean.Impl.ISA.X86.TapSpendLoadedMemory

/-!
  # The class of the checker in the concrete memory on x86-64

  The caller's memory has a checker of the generic class, or one with a
  signature cache if the context has a cache.

  Checked claims:
  * `cacheCode`, `tableCode`: the functions of the caching checker and of the
    cache are there after the loader has run.
  * `importedAt`: so is the address of a function of the thread library.
  * `methodsAt`, `timelocksAt`: the tables of both classes name the functions
    of the generic class for the signature checks and the timelocks.
  * `ecdsaClass`, `schnorrClass`: the checker of the caller belongs to the
    class that fits its cache and the outside functions.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core (LoadedCache)
open BtcLean.Impl.ISA.Core.CacheLoader (seat)
open BtcLean.Impl.ISA.Core.WitnessLoader (checkerAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Script (CheckContext SignatureCache)
open CheckSig (CacheRefers EcdsaClass VerifierClass)
open Interpreter (TimelockMethods)
open Verify.SequencePool (permissions executable imageIndex readable)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {empty : Bool}
  {sig pk : List UInt8} {items : List (List UInt8)} {ctx : CheckContext} {coin : Coin}
  {seen : Option LoadedCache} {known : Option SignatureCache}

/-- The memory of the caller for a Taproot spend. -/
abbrev tapMemory (seen : Option LoadedCache) (ctx : CheckContext) (coin : Coin)
    (items : List (List UInt8)) (empty : Bool) (sig pk : List UInt8) : Memory :=
  memory (carried (revealed seen ctx coin items)) empty sig pk

/-- The services that hash and copy. -/
theorem hashServices (small : pk.length ≤ 10000) (k : CoreSha.Service) :
    Mapped k.base k.code (tapMemory seen ctx coin items empty sig pk) ∧
      UserSpan permissions.executable k.base k.code.size := by
  have listed : (Verify.SequencePool.parts pk)[imageIndex k.base]? =
      some (.image k.base k.code) := by
    cases k <;> rfl
  refine ⟨image small listed ?_, ?_⟩
  · cases k <;> decide +kernel
  · cases k <;> exact executable (by decide +kernel) (by decide +kernel)

/-- The functions that a checker with a cache runs. -/
theorem cacheCode (small : pk.length ≤ 10000) (k : CacheCode) :
    Mapped k.base k.code (tapMemory seen ctx coin items empty sig pk) ∧
      UserSpan permissions.executable k.base k.code.size := by
  have own (listed : (k.base, k.code) ∈ cacheCodes)
      (ok : 0x50000 ≤ k.base.toNat ∧ k.base.toNat + k.code.size ≤ 0xc00000) :
      Mapped k.base k.code (tapMemory seen ctx coin items empty sig pk) ∧
        UserSpan permissions.executable k.base k.code.size :=
    ⟨cachingInstalled small _ (List.mem_append_left _ (List.mem_map_of_mem listed)),
      executable ok.1 ok.2⟩
  cases k with
  | service k => exact hashServices small k
  | ecdsaBase => exact helper small .verifier
  | _ => exact own (by simp [cacheCodes]) (by decide +kernel)

/-- The functions of the cache itself. -/
theorem tableCode (small : pk.length ≤ 10000) (k : CacheTableCode) :
    Mapped k.base k.code (tapMemory seen ctx coin items empty sig pk) ∧
      UserSpan permissions.executable k.base k.code.size := by
  have own (listed : (k.base, k.code) ∈ cacheCodes)
      (ok : 0x50000 ≤ k.base.toNat ∧ k.base.toNat + k.code.size ≤ 0xc00000) :
      Mapped k.base k.code (tapMemory seen ctx coin items empty sig pk) ∧
        UserSpan permissions.executable k.base k.code.size :=
    ⟨cachingInstalled small _ (List.mem_append_left _ (List.mem_map_of_mem listed)),
      executable ok.1 ok.2⟩
  cases k with
  | get => exact cacheCode small .get
  | _ => exact own (by simp [cacheCodes]) (by decide +kernel)

/-- The global offset table names a function of the thread library. -/
theorem importedAt (small : pk.length ≤ 10000) :
    readLE (tapMemory seen ctx coin items empty sig pk) coreAMD64ThreadsGOT 8 = imports.threads :=
  (cachingInstalled small).wordAt (Segment.listed (i := 18) rfl)

/-- The checker of the caller refers to the salted contexts. -/
private theorem cacheRefers {one : LoadedCache} (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory seen ctx coin items empty sig pk)) (some : seen = some one) :
    CacheRefers permissions H stack (tapMemory seen ctx coin items empty sig pk) checkerAt seat
      one.cache :=
  have ready := revealedCache (ctx := ctx) (coin := coin) (items := items) (empty := empty)
    (sig := sig) small some
  { linked := cacheCode small
    object := foreign held (by decide) (by decide)
    place := ready.place
    contexts := foreign held (by decide) (by decide)
    salted := ready.salted
    idle := fun _ mem => absurd mem List.not_mem_nil
    hidden := Heap.private_nil }

/-- The library answers the lookups in the cache of the checker, if it has
one. -/
def LooksUp (lib : Library) (known : Option SignatureCache) : Prop :=
  ∀ cache, known = some cache → lib.Covers (CacheGet.library permissions seat cache.known)

/-- Then it has what a checker that only reads this cache calls. -/
theorem LooksUp.answers (lookup : LooksUp lib known) :
    Answers H lib (known.map (LoadedCache.mk · false)) known := by
  cases known with
  | none => exact .generic
  | some cache => exact .lookup cache (lookup cache rfl)

/-- Both tables name the signature checks of the generic class. -/
theorem methodsAt (small : pk.length ≤ 10000) :
    readLE (tapMemory seen ctx coin items empty sig pk) (methodsOf seen) 8 =
        coreAMD64CheckECDSASignatureBase ∧
      readLE (tapMemory seen ctx coin items empty sig pk) (methodsOf seen + 8#64) 8 =
        coreAMD64CheckSchnorrSignatureBase := by
  cases seen with
  | none =>
    exact ⟨field (a := coreAMD64TransactionCheckerSlot)
        (j := imageIndex coreAMD64TransactionCheckerSlot) small rfl (by decide),
      (tapField small (List.mem_of_getElem? (i := 13) rfl)).trans (by decide)⟩
  | some cache =>
    exact ⟨(cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot)
        (Segment.listed (i := 12) rfl),
      (cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 8#64)
        (Segment.listed (i := 13) rfl)⟩

/-- Both tables name the timelock checks of the generic class. -/
theorem timelocksAt (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory seen ctx coin items empty sig pk)) :
    TimelockMethods permissions H stack (tapMemory seen ctx coin items empty sig pk)
      (methodsOf seen) := by
  cases seen with
  | none => exact timelocks small held
  | some cache =>
    change TimelockMethods permissions H stack _ coreAMD64CachingCheckerSlot
    exact {
      lockTime := (cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 16#64)
        (Segment.listed (i := 14) rfl)
      sequence := (cachingInstalled small).wordAt (p := coreAMD64CachingCheckerSlot + 24#64)
        (Segment.listed (i := 15) rfl)
      read := readable (by decide)
      own := held.owned (by decide)
      away := apart (.inr (by decide)) (by decide) }

/-- The class of the caller's checker for ECDSA signatures. -/
theorem ecdsaClass (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory seen ctx coin items empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (answers : Answers H lib seen known) :
    EcdsaClass permissions H lib stack (tapMemory seen ctx coin items empty sig pk) checkerAt
      (methodsOf seen) known := by
  have method : readLE (tapMemory seen ctx coin items empty sig pk)
      (coreAMD64CachingCheckerSlot + 48#64) 8 = coreAMD64CachingVerifyECDSASignatureBase :=
    (cachingInstalled small).wordAt (Segment.listed (i := 16) rfl)
  cases answers with
  | generic =>
    exact .generic rfl (field (a := coreAMD64TransactionCheckerSlot + 48#64)
      (j := imageIndex (coreAMD64TransactionCheckerSlot + 48)) small rfl (by decide))
  | lookup cache cover =>
    exact ⟨[], .caching cache seat rfl rfl method { cacheRefers small held rfl with
      sha := sha
      lookup := cover
      store := (revealedCache small rfl).store
      stored := fun _ mem => absurd mem List.not_mem_nil
      table := fun _ mem => absurd mem List.not_mem_nil }⟩
  | verifiers one ecdsa =>
    exact ⟨[], .answered seat.place one.cache rfl rfl method ecdsa (cacheRefers small held rfl)⟩

/-- The class of the caller's checker for Schnorr signatures. -/
theorem schnorrClass (small : pk.length ≤ 10000)
    (held : Reserved H (tapMemory seen ctx coin items empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (answers : Answers H lib seen known) :
    VerifierClass permissions H lib stack (tapMemory seen ctx coin items empty sig pk) checkerAt
      (readLE (tapMemory seen ctx coin items empty sig pk) (methodsOf seen + 56#64) 8)
      coreAMD64VerifySchnorrSignatureBase coreAMD64CachingVerifySchnorrSignatureBase
      (CacheVerifySchnorr.schnorrAnswers permissions) known [] := by
  have method : readLE (tapMemory seen ctx coin items empty sig pk)
      (coreAMD64CachingCheckerSlot + 56#64) 8 = coreAMD64CachingVerifySchnorrSignatureBase :=
    (cachingInstalled small).wordAt (Segment.listed (i := 17) rfl)
  cases answers with
  | generic =>
    exact .generic rfl rfl
      ((tapField small (List.mem_of_getElem? (i := 14) rfl)).trans (by decide))
  | lookup cache cover =>
    exact .caching cache seat rfl rfl method { cacheRefers small held rfl with
      sha := sha
      lookup := cover
      store := (revealedCache small rfl).store
      stored := fun _ mem => absurd mem List.not_mem_nil
      table := fun _ mem => absurd mem List.not_mem_nil }
  | verifiers one _ schnorr =>
    exact .answered seat.place one.cache rfl rfl method schnorr (cacheRefers small held rfl)

end BtcLean.Impl.ISA.X86.ScriptHash.Loaded
