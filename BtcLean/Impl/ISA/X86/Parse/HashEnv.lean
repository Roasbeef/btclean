import BtcLean.Impl.ISA.X86.Parse.ParseHost

/-!
  # The code and the library of Core's transaction hashes on x86-64

  Checked claims:
  * `HashEnv.frozen`: the facts survive changes of writable bytes.
  * `ParseHost.hashing`: the environment of the readers has these facts.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Parse (GuardIs)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- What the functions for the hashes need besides their arguments. -/
structure HashEnv (p : Permissions) (lib : Library) (fs v : Word) (m : Memory) : Prop where
  /-- The guard and the C library. -/
  host : Host p lib fs
  /-- The value of the guard. -/
  known : GuardIs (user p) (fs + 40#64) v m
  /-- The functions of the hasher and the function that hashes a length. -/
  hash : HashHost p lib m
  /-- The other code. -/
  code : Linked p CoreParseAMD64.image m

/-- The facts survive changes of writable bytes. -/
theorem HashEnv.frozen {p : Permissions} {lib : Library} {fs v : Word} {m heap : Memory}
    (h : HashEnv p lib fs v m) (keep : Frozen (user p) m heap) : HashEnv p lib fs v heap :=
  ⟨h.host, h.known.frozen keep, h.hash.frozen keep, h.code.frozen keep⟩

/-- The environment of the readers has all of it. -/
theorem ParseHost.hashing {p : Permissions} {lib : Library} {H : Heap (UserData p)}
    {fs kind v : Word} {m : Memory} (h : ParseHost p lib H fs kind v m) : HashEnv p lib fs v m :=
  ⟨h.host, h.known, h.hash, h.code⟩

end BtcLean.Impl.ISA.X86.Parse
