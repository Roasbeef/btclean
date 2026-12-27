/-!
  # The type `StreamCall`

  This type belongs to `StreamLibrary.lean`:
  the string streams of the C++ library on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

/-- The functions of the C++ library and of `tinyformat` that work on a string stream. -/
inductive StreamCall where
  /-- The constructor of `std::ostringstream`. -/
  | create
  /-- `tinyformat::detail::formatImpl`. -/
  | print
  /-- `std::stringbuf::str`. -/
  | text
  /-- The destructor of `std::ostringstream`. -/
  | destroy

end BtcLean.Impl.ISA.RV64.Chain
