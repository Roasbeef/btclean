import BtcLean.Impl.ISA.RV64.Parse.HashWord
import BtcLean.Impl.ISA.RV64.Parse.ParseHost

/-!
  # The code and the library of Core's transaction hashes on RV64

  Checked claims:
  * `HashEnv.frozen`: the facts survive changes of writable bytes.
  * `ParseHost.hashing`: the environment of the readers has these facts.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- What the functions for the hashes need besides their arguments. -/
structure HashEnv (p : Permissions) (lib : Library) (cell : Word) (m : Memory) : Prop where
  /-- The guard and the C library. -/
  host : Host p lib cell m
  /-- The functions of the hasher. -/
  cover : lib.Covers (CoreSha.library p)
  /-- Their code. -/
  hasher : Linked p hasherImage m
  /-- The code that hashes a length. -/
  lengths : Linked p CoreTxHashRV64.image m
  /-- The other code. -/
  code : Linked p CoreParseRV64.image m
  /-- Constants for the numbers of records. -/
  rows : Inverses p m

variable {p : Permissions} {lib : Library} {cell : Word} {m heap : Memory}

/-- The facts survive changes of writable bytes. -/
theorem HashEnv.frozen (h : HashEnv p lib cell m) (keep : Frozen p m heap) :
    HashEnv p lib cell heap :=
  ⟨h.host.frozen keep, h.cover, h.hasher.frozen keep, h.lengths.frozen keep, h.code.frozen keep,
    h.rows.frozen keep⟩

/-- The environment of the readers has all of it. -/
theorem ParseHost.hashing {H : Heap (CoreSpend.Data p)} {kind v : Word}
    (h : ParseHost p lib H cell kind v m) : HashEnv p lib cell m :=
  ⟨h.host, h.hash.cover, h.hash.hasher, h.hash.lengths, h.code, h.rows⟩

end BtcLean.Impl.ISA.RV64.Parse
