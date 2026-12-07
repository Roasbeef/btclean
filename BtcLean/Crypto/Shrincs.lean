import BtcLean.Crypto.Shrincs.Scheme
import BtcLean.Crypto.Shrincs.AddressRange.Scheme
/-!
  # SHRINCS

  The SHRINCS hash-based signature scheme (a stateful WOTS+C/FXMSS path
  bound to a stateless SLH-DSA path), transcribed function for function
  from the reference implementation `impl/shrincs.py` of the SHRINCS BIP
  (`SHRINCS/shrincs-bip`, commit `d1c8fdc`). See
  `BtcLean/Crypto/Shrincs/README.md` for the module map and the places the
  transcription differs in structure from the reference.
-/
