import BtcLean.Script.Spend.SignatureCache

/-!
  # The signature cache of a loaded checker

  A checker with a signature cache has a flag. It tells whether the checker
  stores the entries of the signatures that it finds valid.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Script (SignatureCache)

/-- The signature cache that a checker refers to. -/
structure LoadedCache where
  /-- The salt and the entries. -/
  cache : SignatureCache
  /-- The checker stores new entries. -/
  store : Bool := false

end BtcLean.Impl.ISA.Core
