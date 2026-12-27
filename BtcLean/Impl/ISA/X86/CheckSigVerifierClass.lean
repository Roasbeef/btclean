import BtcLean.Impl.ISA.X86.CacheHeld

/-!
  # The two classes of signature checkers on x86-64

  The method table of a checker names the function that verifies a signature.
  GenericTransactionSignatureChecker verifies each signature.
  CachingTransactionSignatureChecker asks the signature cache first.

  Checked claims:
  * The class of a checker is the same at each later point.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat)

/-- The class of the checker at `this`. The method table names the function
`entry`. The generic class has the function `own` there, and the caching class
has the function `cached`. A lookup may change the ranges in `idle`. -/
inductive VerifierClass (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (this entry own cached : Word) (seen : Option SignatureCache)
    (idle : List (Word × Nat)) : Prop where
  /-- The generic class has no cache. -/
  | generic (none : seen = none) (quiet : idle = []) (method : entry = own)
  /-- The caching class with the cache at `seat`. -/
  | caching (cache : SignatureCache) (seat : CacheSeat) (some : seen = some cache)
      (quiet : idle = seat.idle) (method : entry = cached)
      (held : CacheHeld p H lib S base this seat cache)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S T : Word × Nat}
  {base m : Memory} {this entry entry' own cached : Word} {seen : Option SignatureCache}
  {idle : List (Word × Nat)} {mine : List (Word × Nat)} {k : Nat}

/-- The class at a later point of the caller. -/
theorem VerifierClass.later (h : VerifierClass p H lib S base this entry own cached seen idle)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S)
    (same : entry' = entry) : VerifierClass p H lib T m this entry' own cached seen idle := by
  subst same
  cases h with
  | generic none quiet method => exact .generic none quiet method
  | caching cache seat some quiet method held =>
    exact .caching cache seat some quiet method (held.later write work part)

/-- No caller relies on the ranges that a lookup changes. -/
theorem VerifierClass.hidden (h : VerifierClass p H lib S base this entry own cached seen idle) :
    H.Private idle := by
  cases h with
  | generic none quiet method => exact quiet ▸ Heap.private_nil
  | caching cache seat some quiet method held => exact quiet ▸ held.hidden

/-- They are writable. -/
theorem VerifierClass.writable (h : VerifierClass p H lib S base this entry own cached seen idle) :
    ∀ r ∈ idle, UserSpan p.writable r.1 r.2 := by
  cases h with
  | generic none quiet method => simp [quiet]
  | caching cache seat some quiet method held => exact quiet ▸ held.idle

/-- The class of a checker that verifies ECDSA signatures. Its method table is
at `table`. -/
def EcdsaClass (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base : Memory) (this table : Word) (seen : Option SignatureCache) : Prop :=
  ∃ idle, VerifierClass p H lib S base this (readLE base (table + 48#64) 8)
    EvalImages.coreAMD64VerifyECDSASignatureBase EvalImages.coreAMD64CachingVerifyECDSASignatureBase
    seen idle

/-- A checker without a cache that names the function of the generic class. -/
theorem EcdsaClass.generic {table : Word} (none : seen = none)
    (method : readLE base (table + 48#64) 8 = EvalImages.coreAMD64VerifyECDSASignatureBase) :
    EcdsaClass p H lib S base this table seen := ⟨[], .generic none rfl method⟩

/-- The class at a later point of the caller. -/
theorem EcdsaClass.later {table : Word} (h : EcdsaClass p H lib S base this table seen)
    (write : UserSpan p.writable S.1 S.2) (work : HeapWork H S base m mine k) (part : Part T S)
    (same : readLE m (table + 48#64) 8 = readLE base (table + 48#64) 8) :
    EcdsaClass p H lib T m this table seen :=
  h.imp fun _ kind => kind.later write work part same

end BtcLean.Impl.ISA.X86.CheckSig
