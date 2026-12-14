import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.Initial

/-!
  # Equality of the two key-hash operands

  The machine holds a computed digest and a twenty-byte script
  slice. Their physical locations need not coincide.

  Checked claims:
  * Bytewise equality over both ranges holds exactly when Lean's
    HASH160 of the public-key bytes equals the locking hash.
-/

namespace BtcLean.Impl.ISA.DigestEqual

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {a b : Word} {key h : List UInt8}

/-- All twenty comparisons of the live bytes agree precisely when
the digest of the key matches the script's hash. -/
theorem agrees (size : h.length = 20)
    (left : ∀ j (hj : j < (Hash160.hash160 key).length),
      m (a + word j) = (Hash160.hash160 key)[j].toBitVec)
    (right : ∀ j (hj : j < h.length), m (b + word j) = h[j].toBitVec) :
    (∀ j : Nat, j < 20 → m (a + word j) = m (b + word j)) ↔ Hash160.hash160 key = h := by
  have count := Hash160.hash160_length key
  constructor
  · intro eq
    apply List.ext_getElem (count.trans size.symm)
    intro j hj hk
    exact UInt8.toBitVec_inj.mp
      ((left j hj).symm.trans ((eq j (hj.trans_le count.le)).trans (right j hk)))
  intro eq j hj
  rw [right j (hj.trans_le size.ge), left j (hj.trans_le count.ge)]
  simp only [eq]

end BtcLean.Impl.ISA.DigestEqual
