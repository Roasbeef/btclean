import BtcLean.Impl.ISA.X86.Chain.Go.Call
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The Go runtime for the block validation of btcd on x86-64

  Compiled Go code allocates objects through `newobject` and `makeslice`. If
  the garbage collector is marking, a store of a pointer first reports the old
  and the new pointer in a buffer. The function `gcWriteBarrier` returns a
  free place in this buffer.

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Fresh Scratch)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the flag that turns the write barrier on. -/
abbrev barrierFlag : Word := 0xfd5ef0#64

/-- The registers that `gcWriteBarrier` keeps besides those of every call:
all general registers except R11. -/
def barrierKeeps : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 46, 47]

/-- The entry `at_` gives a free place of `n` bytes in the buffer. R11 points
to it. -/
def Barrier (G : Program) (at_ : Word) (n : Nat) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Ready G S r m [] [] G.deep 0 →
    Leads G.p G.lib ⟨at_, r, f, m, fs⟩ (Returned G ⟨at_, r, f, m, fs⟩ [] 0 fun q heap =>
      Keeps barrierKeeps q r ∧ Owned (reads G.p) (writes G.p) 8 (q 11, n) ∧
        Scratch G.base heap (q 11, n))

/-- The runtime functions. -/
structure Runtime (G : Program) : Prop where
  /-- The flag of the write barrier can be read. -/
  flag : Shown (reads G.p) 4 (barrierFlag, 4)
  /-- `newobject` returns a zeroed object. The type gives its size. -/
  newObject : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n al : Nat),
    Ready G S r m [(r 4 + 8#64, 8)] [] G.deep G.fee → Within S.I (r 0, 48) →
    readLE S.start (r 0) 8 = BitVec.ofNat 64 n → n ≤ 4096 → n % al = 0 → 8 % al = 0 →
    Leads G.p G.lib ⟨0x421c20#64, r, f, m, fs⟩
      (Returned G ⟨0x421c20#64, r, f, m, fs⟩ [(r 4 + 8#64, 8)] G.fee fun q heap =>
        Fresh G.base m heap [] (q 0, n) ∧ Owned (reads G.p) (writes G.p) al (q 0, n) ∧
          Zeros heap (q 0) n)
  /-- `gcWriteBarrier1` returns room for one pointer. -/
  barrier1 : Barrier G 0x4901e0#64 8
  /-- `gcWriteBarrier2` returns room for two pointers. -/
  barrier2 : Barrier G 0x490200#64 16
  /-- `gcWriteBarrier4` returns room for four pointers. -/
  barrier4 : Barrier G 0x490240#64 32

end BtcLean.Impl.ISA.X86.Go
