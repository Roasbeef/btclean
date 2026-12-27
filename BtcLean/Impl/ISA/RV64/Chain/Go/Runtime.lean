import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The Go runtime for the block validation of btcd on RV64

  Compiled Go code allocates objects through `newobject` and `makeslice`. If
  the garbage collector is marking, a store of a pointer first reports the old
  and the new pointer in a buffer. The function `gcWriteBarrier` returns a
  free place in this buffer.

  Each field is the theorem that a proof of the machine code of the function
  would give. The addresses are those of the linked binary.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The address of the flag that turns the write barrier on. -/
abbrev barrierFlag : Word := 0xa9bd00#64

/-- The registers that `gcWriteBarrier` keeps. -/
def barrierKeeps : List Nat :=
  [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28,
    29, 30]

/-- The entry `at_` gives a free place of `n` bytes in the buffer. -/
def Barrier (G : Program) (at_ : Word) (n : Nat) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (m : Memory), Ready G S r m [] [] G.deep 0 →
    Leads G.p G.lib ⟨at_, r, m⟩ (Returned G ⟨at_, r, m⟩ [] 0 fun q heap =>
      Keeps barrierKeeps q r ∧ Owned G.p.readable G.p.writable 8 (q 24, n) ∧
        Scratch G heap (q 24, n))

/-- The runtime functions. -/
structure Runtime (G : Program) : Prop where
  /-- The flag of the write barrier can be read. -/
  flag : Shown G.p.readable 4 (barrierFlag, 4)
  /-- `newobject` returns a zeroed object. The type gives its size. -/
  newObject : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n al : Nat),
    Ready G S r m [(r 2 + 8#64, 8)] [] G.deep G.fee → Within S.I (r 10, 48) →
    readLE S.start (r 10) 8 = BitVec.ofNat 64 n → n ≤ 4096 → n % al = 0 → 8 % al = 0 →
    Leads G.p G.lib ⟨0x29c90#64, r, m⟩
      (Returned G ⟨0x29c90#64, r, m⟩ [(r 2 + 8#64, 8)] G.fee fun q heap =>
        Fresh G m heap [] (q 10, n) ∧ Owned G.p.readable G.p.writable al (q 10, n) ∧
          Zeros heap (q 10) n)
  /-- `gcWriteBarrier1` returns room for one pointer. -/
  barrier1 : Barrier G 0x81b30#64 8
  /-- `gcWriteBarrier2` returns room for two pointers. -/
  barrier2 : Barrier G 0x81b40#64 16
  /-- `gcWriteBarrier4` returns room for four pointers. -/
  barrier4 : Barrier G 0x81b60#64 32

end BtcLean.Impl.ISA.RV64.Go
