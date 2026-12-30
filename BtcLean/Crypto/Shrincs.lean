import BtcLean.Crypto.Shrincs.Scheme
import BtcLean.Crypto.Shrincs.AddressRange.Scheme
/-!
  # SHRINCS

  The SHRINCS hash-based signature scheme (a stateful WOTS+C/FXMSS path
  bound to a stateless SLH-DSA path), adapted
  from the reference implementation `impl/shrincs.py` of the SHRINCS BIP
  (BIP363, commit `19e39029`). See
  `BtcLean/Crypto/Shrincs/README.md` for the module map and the places the
  transcription differs in structure from the reference.
-/
