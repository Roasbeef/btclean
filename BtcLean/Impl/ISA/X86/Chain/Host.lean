import BtcLean.Impl.ISA.X86.Chain.ByteLibrary
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The surroundings of Core's block validation on x86-64

  Every function of Core copies a stack guard into its frame and compares the
  copy before it returns. The guard is 40 bytes behind the thread base. The
  program never writes it. The code and the replies of the C library change
  writable bytes only. The library contains `memcpy`, `memmove` and `memset`.

  Checked claims:
  * `Host.live`: a pointer to a readable byte is not null.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack guard and the library. `fs` is the thread base. -/
structure Host (p : Permissions) (lib : Library) (fs : Word) : Prop where
  /-- The guard can be read. -/
  guard : Shown (reads p) 8 (fs + 40#64, 8)
  /-- The guard is never written. -/
  guardFixed : Fixed (writes p) (fs + 40#64, 8)
  /-- The library changes writable bytes only. -/
  keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem
  /-- The library has the byte functions. -/
  bytes : lib.Covers (byteLibrary p)
  /-- Nothing is mapped at the null address. -/
  null : ¬p.readable 0#64

variable {p : Permissions} {lib : Library} {fs a : Word}

/-- A pointer to a readable byte is not null. -/
theorem Host.live (h : Host p lib fs) (shown : Shown (reads p) 1 (a, 1)) : a ≠ 0#64 := by
  rintro rfl
  exact h.null (shown.read.2 0 Nat.one_pos).2

end BtcLean.Impl.ISA.X86.Chain
