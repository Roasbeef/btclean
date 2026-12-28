import BtcLean.Impl.ISA.BlockImages.GoSha1AMD64
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.GoMove.Move
import BtcLean.Impl.ISA.X86.GoSha1.Block

/-!
  # btcd's SHA-1 functions in the x86-64 program

  The methods of the digest call `runtime.memmove` and a function that selects
  one of three block functions. Two bytes tell if the processor has SHA or AVX2
  instructions, and a third one is set only in the FIPS mode of Go. The Go
  runtime sets them at the start. The proofs are about the values of the
  loader, which select the portable function.

  Checked claims:
  * The linked code and the three bytes stay in place after every change of
    writable bytes.
  * `leads_compress`: the selected function compresses the blocks of its input.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.Sha (slice slice_changes)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_changes)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The bytes `useAVX2` and `useSHANI`. -/
abbrev cpuFlags : Word × Nat := (16690113#64, 2)

/-- The variable `crypto/fips140.enabled`. -/
abbrev fipsEnabled : Word × Nat := (16690118#64, 1)

/-- The code and the data of the hash functions in memory. -/
structure Program (p : Permissions) (m : Memory) : Prop where
  /-- The methods are loaded. -/
  methods : Linked p GoSha1AMD64.image m
  /-- The block function is loaded. -/
  block : blockCode.Loaded (user p) m
  /-- The copy function of the runtime is loaded. -/
  move : Loaded p (GoMoveAMD64.image .memmove) m
  /-- The bytes about the processor can be read. -/
  cpu : Shown (reads p) 1 cpuFlags
  /-- They are never written. -/
  cpuFixed : Fixed (writes p) cpuFlags
  /-- The function for AVX2 is not selected. -/
  noAVX2 : readLE m 16690113#64 1 = 0#64
  /-- The function for the SHA instructions is not selected. -/
  noSHA : readLE m 16690114#64 1 = 0#64
  /-- The variable of the FIPS mode can be read. -/
  fips : Shown (reads p) 1 fipsEnabled
  /-- It is never written. -/
  fipsFixed : Fixed (writes p) fipsEnabled
  /-- The FIPS mode is off. -/
  noFips : readLE m 16690118#64 1 = 0#64

variable {p : Permissions} {lib : Library} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {fs : Word} {n c : Nat}

/-- The program stays in place. -/
theorem Program.frozen (h : Program p m) (keep : Frozen (user p) m heap) : Program p heap :=
  { h with
    methods := h.methods.frozen keep
    block := h.block.frozen keep
    move := h.move.frozen keep
    noAVX2 := by
      have := keep.part (p := user p) (off := 0) (k := 1) h.cpuFixed (by decide)
      exact Eq.trans (by simpa using this) h.noAVX2
    noSHA := (keep.part (p := user p) (off := 1) (k := 1) h.cpuFixed (by decide)).trans h.noSHA
    noFips := by
      have := keep.part (p := user p) (off := 0) (k := 1) h.fipsFixed (by decide)
      exact Eq.trans (by simpa using this) h.noFips }

set_option maxRecDepth 65536

/-- The selected block function compresses the blocks at RBX into the state at RAX. -/
theorem leads_compress (prog : Program p m) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 8 (r 4 - 176#64, 176))
    (top : Shown (reads p) 8 (r 4, 8)) (args : Owned (reads p) (writes p) 8 (r 4 + 8#64, 32))
    (guard : Shown (reads p) 8 (r 14 + 16#64, 8)) (room : Room m r 176)
    (count : r 1 = BitVec.ofNat 64 (64 * n)) (cap : r 7 = BitVec.ofNat 64 c) (fits : 64 * n ≤ c)
    (small : c < 2 ^ 63) (state : Owned (reads p) (writes p) 1 (r 0, 20))
    (chunk : Shown (reads p) 1 (r 3, 64 * n)) (one : Apart (r 4 - 176#64, 216) (r 0, 20))
    (two : Apart (r 4 - 176#64, 216) (r 3, 64 * n)) (gap : Apart (r 0, 20) (r 3, 64 * n))
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem) :
    Leads p lib ⟨5869504#64, r, f, m, fs⟩ (Returned savedGo ⟨5869504#64, r, f, m, fs⟩
      [(r 4 - 176#64, 176), (r 4 + 8#64, 32), (r 0, 20)] fun _ heap =>
        chaining heap (r 0) =
          ShortHash.sha1.rounds (chaining m (r 0)) (slice m (r 3) (64 * n))) := by
  have code := prog.methods .sha1Block
  have block := prog.block
  have cpu := prog.cpu
  have cpuFixed := prog.cpuFixed
  have noAVX2 := prog.noAVX2
  have noSHA := prog.noSHA
  x_run code
  rw [ite_eq_right (room.small (by decide))]
  x_run code
  x_run code
  x_run code
  x_call leads_block (n := n) (c := c) ‹_›
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ with q h after done
  x_run code
  x_return
  rw [done, chaining_changes (m := m) (qs := [(r 4 - 176#64, 176), (r 4 + 8#64, 32)]) (by region)
    (by region), slice_changes (m := m) (qs := [(r 4 - 176#64, 176), (r 4 + 8#64, 32)]) (by region)
    (by region)]

end BtcLean.Impl.ISA.X86.GoSha1
