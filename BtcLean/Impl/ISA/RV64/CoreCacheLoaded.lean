import BtcLean.Impl.ISA.Core.CacheLoader
import BtcLean.Impl.ISA.RV64.CacheHeld
import BtcLean.Impl.ISA.RV64.CoreTaprootLoadedMemory
import BtcLean.Impl.ISA.RV64.CoreThrowLoaded
import BtcLean.Impl.ISA.RV64.CoreVerifierClass
import BtcLean.Impl.ISA.RV64.CoreWitnessLoadedCall

/-!
  # A caching checker in the concrete memory on RV64

  The loader of the P2SH proofs lacks the code and the method table of the
  checker with a signature cache. Here the caller supplies them at their linked
  addresses.

  Checked claims:
  * `cacheCode`: the code is there after the loader has run.
  * `methodsAt`, `timelocksAt`: the tables of both classes name the functions
    of the generic class for the signature checks and the timelocks.
  * `ecdsaClass`, `schnorrClass`: the checker of the caller belongs to the
    class with a cache exactly if the context has one.
  * `cached_kept`: the parts leave the caller's own objects and the
    transaction alone.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.CacheLoader (Ready seat)
open BtcLean.Impl.ISA.Core.Legacy (Installed)
open BtcLean.Impl.ISA.Core.WitnessLoader (checkerAt)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SignatureCache)
open CoreEval (TimelockMethods)
open CoreSpend (CacheHeld Data EcdsaClass VerifierClass)

set_option maxRecDepth 65536

variable {H : Heap (Data permissions)} {lib : Library} {m : Memory} {empty : Bool}
  {sig pk : List UInt8} {seen : Option SignatureCache} {a v x : Word}

/-- The method table of the checker with a cache. -/
def cachingMethods : Word := coreRV64CachingCheckerSlot

/-- The method table of the checker for a context with this cache. -/
def methodsOf : Option SignatureCache → Word
  | none => methods
  | some _ => cachingMethods

/-- The code and the method table of the checker with a cache in the order of
their addresses. -/
def cachingParts : List Segment :=
  cacheCodes.map (fun c => .image c.1 c.2) ++
    [.field cachingMethods coreRV64CachingCheckerRelocations[1],
      .field (cachingMethods + 8) coreRV64CachingCheckerRelocations[2],
      .field (cachingMethods + 16) coreRV64CachingCheckerRelocations[3],
      .field (cachingMethods + 24) coreRV64CachingCheckerRelocations[4],
      .field (cachingMethods + 48) coreRV64CachingCheckerRelocations[7],
      .field (cachingMethods + 56) coreRV64CachingCheckerRelocations[8]]

/-- The caller's memory with these parts. -/
def cached (m : Memory) : Memory := Segment.loadWith m cachingParts

/-- The parts do not overlap. -/
private theorem cachingOrdered : Segment.ordered 0 cachingParts = true := by decide +kernel

/-- Their addresses. -/
private def cachingRanges : List (Nat × Nat) :=
  cachingParts.map fun s => (s.start.toNat, s.start.toNat + s.size)

private theorem cachingFree : Free cachingRanges := by decide +kernel

/-- All parts lie in the low part of the memory. -/
private theorem cachingPlace : ∀ s ∈ cachingParts,
    0x60000 ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by decide +kernel

/-- The parts of an exception lie elsewhere. -/
private theorem cachingThrow : ∀ s ∈ throwParts, ∀ t ∈ cachingParts,
    s.start.toNat + s.size ≤ t.start.toNat ∨
      t.start.toNat + t.size ≤ s.start.toNat ∧ s.start.toNat + s.size ≤ 0x1000000 := by
  decide +kernel

/-- The stack, the script objects and the transaction stay as they are. -/
theorem cached_kept (away : x.toNat < 0x60000 ∨ 0x1000000 ≤ x.toNat) : cached m x = m x :=
  Segment.outsideWith fun s listed => by
    have := cachingPlace s listed
    rw [BitVec.toNat_sub]
    omega

/-- Each part is in memory after the loader has run. -/
private theorem cachingInstalled (small : pk.length ≤ 10000) :
    Installed (memory (thrown (cached m)) empty sig pk) cachingParts := by
  intro s listed j lt
  have place := cachingPlace _ listed
  have at_ : (s.start + word j).toNat = s.start.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine (free_of cachingFree small (List.mem_map_of_mem listed) (by omega) (by omega)).trans
    ((Segment.outsideWith fun t other => ?_).trans
      (Segment.installedWith cachingOrdered listed j lt))
  have := cachingThrow t other s listed
  rw [BitVec.toNat_sub, at_]
  omega

/-- A listed word of the method table has its value. -/
private theorem cacheEntry (small : pk.length ≤ 10000) (listed : Segment.field a v ∈ cachingParts) :
    readLE (memory (thrown (cached m)) empty sig pk) a 8 = v :=
  (cachingInstalled small).wordAt listed

/-- The functions that a checker with a cache runs. -/
theorem cacheCode (small : pk.length ≤ 10000) (k : CacheCode) :
    Mapped k.base k.code (memory (thrown (cached m)) empty sig pk) ∧
      TextAccess permissions k.base k.code.size := by
  have own (listed : (k.base, k.code) ∈ cacheCodes)
      (ok : k.base.toNat % 2 = 0 ∧ 0x60000 ≤ k.base.toNat ∧
        k.base.toNat + k.code.size ≤ 0x1000000) :
      Mapped k.base k.code (memory (thrown (cached m)) empty sig pk) ∧
        TextAccess permissions k.base k.code.size :=
    ⟨cachingInstalled small _ (List.mem_append_left _ (List.mem_map_of_mem listed)),
      cacheExecutable listed ok⟩
  cases k with
  | service k => exact hashServices small k
  | ecdsaBase => exact helper small .verifier
  | _ => exact own (by simp [cacheCodes]) (by decide +kernel)

/-- The checker and the cache of the caller. -/
private theorem cacheHeld {cache : SignatureCache} (small : pk.length ≤ 10000)
    (held : Reserved H (memory (thrown (cached m)) empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions))
    (lookup : lib.Covers (CacheGet.library permissions seat cache.known))
    (ready : Ready (memory (thrown (cached m)) empty sig pk) cache) :
    CacheHeld permissions H lib stack (memory (thrown (cached m)) empty sig pk) checkerAt seat
      cache where
  linked := cacheCode small
  sha := sha
  lookup := lookup
  object := foreign held (supplied (by decide) (by decide)) (by decide) (by decide)
  even := by decide
  store := ready.store
  place := ready.place
  contexts := foreign held (supplied (by decide) (by decide)) (by decide) (by decide)
  round := by decide
  salted := ready.salted
  stored := fun _ mem => absurd mem List.not_mem_nil
  table := fun _ mem => absurd mem List.not_mem_nil
  idle := fun _ mem => absurd mem List.not_mem_nil
  hidden := Heap.private_nil

/-- The method table of either class lies among the constants. -/
theorem methodsPlace : 0x282d4 ≤ (methodsOf seen).toNat ∧ (methodsOf seen).toNat + 64 ≤ 0x1000000 ∧
    (methodsOf seen).toNat % 8 = 0 := by
  have tables : (0x282d4 ≤ methods.toNat ∧ methods.toNat + 64 ≤ 0x1000000 ∧ methods.toNat % 8 = 0) ∧
      0x282d4 ≤ cachingMethods.toNat ∧ cachingMethods.toNat + 64 ≤ 0x1000000 ∧
        cachingMethods.toNat % 8 = 0 := by decide
  cases seen
  · exact tables.1
  · exact tables.2

/-- Both tables name the signature checks of the generic class. -/
theorem methodsAt (small : pk.length ≤ 10000) :
    readLE (memory (thrown (cached m)) empty sig pk) (methodsOf seen) 8 =
        coreRV64CheckECDSASignatureBase ∧
      readLE (memory (thrown (cached m)) empty sig pk) (methodsOf seen + 8#64) 8 =
        coreRV64CheckSchnorrSignatureBase := by
  cases seen with
  | none =>
    exact ⟨field (a := methods) (j := imageIndex methods) small rfl (by decide),
      field (a := methods + 8#64) (j := imageIndex (coreRV64TransactionCheckerVTableBase + 24))
        small rfl (by decide)⟩
  | some cache =>
    exact ⟨cacheEntry (a := cachingMethods) small (Segment.listed (i := 6) rfl),
      cacheEntry (a := cachingMethods + 8#64) small (Segment.listed (i := 7) rfl)⟩

/-- Both tables name the timelock checks of the generic class. -/
theorem timelocksAt (small : pk.length ≤ 10000)
    (held : Reserved H (memory (thrown (cached m)) empty sig pk)) :
    TimelockMethods permissions H stack (memory (thrown (cached m)) empty sig pk)
      (methodsOf seen) := by
  cases seen with
  | none => exact timelockMethods small held
  | some cache =>
    change TimelockMethods permissions H stack _ cachingMethods
    exact {
      lockTime := cacheEntry (a := cachingMethods + 16#64) small (Segment.listed (i := 8) rfl)
      lockTimeRead := access (by decide) (by decide)
      sequence := cacheEntry (a := cachingMethods + 24#64) small (Segment.listed (i := 9) rfl)
      sequenceRead := access (by decide) (by decide)
      own := held.owned (by decide)
      away := apart (.inr (by decide)) (by decide) }

/-- The library answers the lookups in the cache of the checker, if it has
one. -/
def LooksUp (lib : Library) (seen : Option SignatureCache) : Prop :=
  ∀ cache, seen = some cache → lib.Covers (CacheGet.library permissions seat cache.known)

/-- A checker without a cache needs no lookups. -/
theorem looksUp_none : LooksUp lib none := fun _ some => absurd some (by simp)

/-- The class of the caller's checker for ECDSA signatures. -/
theorem ecdsaClass (small : pk.length ≤ 10000)
    (held : Reserved H (memory (thrown (cached m)) empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (lookup : LooksUp lib seen)
    (ready : ∀ cache, seen = some cache → Ready (memory (thrown (cached m)) empty sig pk) cache) :
    EcdsaClass permissions H lib stack (memory (thrown (cached m)) empty sig pk) checkerAt
      (methodsOf seen) seen := by
  cases seen with
  | none =>
    exact .generic rfl (field (a := methods + 48#64)
      (j := imageIndex (coreRV64TransactionCheckerVTableBase + 64)) small rfl (by decide))
  | some cache =>
    exact ⟨[], .caching cache seat rfl rfl
      (cacheEntry (a := cachingMethods + 48#64) small (Segment.listed (i := 10) rfl))
      (cacheHeld small held sha (lookup cache rfl) (ready cache rfl))⟩

/-- The class of the caller's checker for Schnorr signatures. -/
theorem schnorrClass (small : pk.length ≤ 10000)
    (held : Reserved H (memory (thrown (cached m)) empty sig pk))
    (sha : lib.Covers (CoreSha.library permissions)) (lookup : LooksUp lib seen)
    (ready : ∀ cache, seen = some cache → Ready (memory (thrown (cached m)) empty sig pk) cache) :
    VerifierClass permissions H lib stack (memory (thrown (cached m)) empty sig pk) checkerAt
      (readLE (memory (thrown (cached m)) empty sig pk) (methodsOf seen + 56#64) 8)
      coreRV64VerifySchnorrSignatureBase coreRV64CachingVerifySchnorrSignatureBase seen [] := by
  cases seen with
  | none =>
    exact .generic rfl rfl (field (a := methods + 56#64)
      (j := imageIndex (coreRV64TransactionCheckerVTableBase + 72)) small rfl (by decide))
  | some cache =>
    exact .caching cache seat rfl rfl
      (cacheEntry (a := cachingMethods + 56#64) small (Segment.listed (i := 11) rfl))
      (cacheHeld small held sha (lookup cache rfl) (ready cache rfl))

end BtcLean.Impl.ISA.RV64.CoreScriptHash.Loaded
