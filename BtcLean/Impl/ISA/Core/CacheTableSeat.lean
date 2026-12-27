import BtcLean.Impl.ISA.Core.CacheSeat
import BtcLean.Impl.ISA.Core.CacheTableFields

/-!
  # A signature cache with its table

  A verifier needs the salts of the cache. Its calls may change the whole
  table.
-/

namespace BtcLean.Impl.ISA.Core

/-- The cache with this table, as a verifier sees it. -/
abbrev CacheTable.seat (T : CacheTable) : CacheSeat where
  place := T.place
  idle := T.moving

end BtcLean.Impl.ISA.Core
