import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # An empty pool for the transactions of disconnected blocks in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)

/-- The object at `a` is empty. It has a list and a hash table with one bucket. The two words
behind the list are the key of the hash function. They can have any value. -/
structure FreshPool (a : Word) (m : Memory) : Prop where
  /-- The memory in use. -/
  usage : readLE m a 8 = 0#64
  /-- The limit of 20 million bytes. -/
  limit : readLE m (a + 8#64) 8 = 20000000#64
  /-- The first node of the list. -/
  next : readLE m (a + 16#64) 8 = a + 16#64
  /-- The last node of the list. -/
  last : readLE m (a + 24#64) 8 = a + 16#64
  /-- The length of the list. -/
  size : readLE m (a + 32#64) 8 = 0#64
  /-- The array of buckets. -/
  buckets : readLE m (a + 56#64) 8 = a + 104#64
  /-- The number of buckets. -/
  count : readLE m (a + 64#64) 8 = 1#64
  /-- The first node of the table. -/
  first : readLE m (a + 72#64) 8 = 0#64
  /-- The number of nodes. -/
  nodes : readLE m (a + 80#64) 8 = 0#64
  /-- The largest average number of nodes in a bucket, which is the single 1.0. -/
  load : readLE m (a + 88#64) 4 = 1065353216#64
  /-- The number of nodes at which the table grows. -/
  grow : readLE m (a + 96#64) 8 = 0#64
  /-- The bucket. -/
  bucket : readLE m (a + 104#64) 8 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
