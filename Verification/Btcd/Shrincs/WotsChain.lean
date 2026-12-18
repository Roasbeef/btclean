import Shrincs.HasherRep
import Shrincs.Address

/-!
  # WOTS chain addresses

  btcd's `wotsTWChain` and `wotsCChain`, which ran one chain at a time
  through `fChain`, are gone: every WOTS chain now runs through
  `(*hasher).chains`, four lanes at a time, and `Chains.lean` proves it. What
  remains here is the address fact the single-chain proofs used, that the
  spec's address for step `j` is the first 18 bytes of the step-0 address
  followed by `j` in four big-endian bytes.

  Checked claims:
  - `pack_lastWord`: an address with last word `j` is the first 18 bytes of
    the same address with any other last word, followed by `j`.
-/

namespace Perennial
namespace ShrincsGo

/-- An address packed with last word `j` is the first 18 bytes of the same
address packed with any last word `w3`, followed by `j` in four big-endian
bytes. -/
theorem pack_lastWord (h i ty w1 w2 w3 j : Nat) :
    BtcLean.Shrincs.Address.pack h i ty w1 w2 j =
      (BtcLean.Shrincs.Address.pack h i ty w1 w2 w3).take 18 ++
        BtcLean.Shrincs.toBytesBE 4 j := by
  simp only [BtcLean.Shrincs.Address.pack]
  rw [List.take_left' (by simp)]

end ShrincsGo
end Perennial
