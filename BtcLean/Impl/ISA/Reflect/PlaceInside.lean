import BtcLean.Impl.ISA.Reflect.Place

/-!
  # Places inside a memory range

  The record has the conditions of an access that do not depend on the
  alignment of its address.
-/

namespace BtcLean.Impl.ISA.Reflect.Place

/-- The whole access lies inside a range that permits it. -/
structure Inside (shapes : List Shape) (base off width : Nat) (write : Bool) (q : Place)
    (s : Shape) : Prop where
  /-- The range has this number. -/
  range : shapes[q.range]? = some s
  /-- The range has the same base address. -/
  base : s.base = base
  /-- The offsets agree. -/
  offset : off = s.offset + q.offset
  /-- The access ends inside the range. -/
  bound : q.offset + width ≤ s.size
  /-- A store needs a writable range. -/
  writable : write = true → s.writable = true

end BtcLean.Impl.ISA.Reflect.Place
