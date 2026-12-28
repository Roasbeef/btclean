import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.Chain.Go.Printable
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
abbrev barrierFlag : Word := 0xaabf20#64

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

/-- The entry `at_` copies a value to a new object. X10 has its type, and X11
points to it. -/
def Box (G : Program) (at_ : Word) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (m : Memory) (n al : Nat),
    Ready G S r m [(r 2 + 8#64, 16)] [(r 11, n)] G.deep G.fee → Within S.I (r 10, 48) →
    readLE S.start (r 10) 8 = BitVec.ofNat 64 n → n ≤ 4096 → n % al = 0 → 8 % al = 0 →
    Shown G.p.readable al (r 11, n) →
    Leads G.p G.lib ⟨at_, r, m⟩
      (Returned G ⟨at_, r, m⟩ [(r 2 + 8#64, 16)] G.fee fun q heap =>
        Fresh G m heap [] (q 10, n) ∧ Owned G.p.readable G.p.writable al (q 10, n) ∧
          Copy m heap (q 10) (r 11) n)

/-- The entry `at_` stores the low `n` bytes of X10. The result may point to a
shared table of small numbers, so nobody may write it. -/
def BoxWord (G : Program) (at_ : Word) (n : Nat) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (m : Memory), Ready G S r m [(r 2 + 8#64, 8)] [] G.deep G.fee →
    Leads G.p G.lib ⟨at_, r, m⟩
      (Returned G ⟨at_, r, m⟩ [(r 2 + 8#64, 8)] G.fee fun q heap =>
        q 10 ≠ 0#64 ∧ Held G (r 2) heap (q 10, n) ∧ Unseen G m (q 10, n) ∧
          Shown G.p.readable n (q 10, n) ∧ (readLE heap (q 10) n).toNat = (r 10).toNat % 256 ^ n)

/-- The runtime functions. -/
structure Runtime (G : Program) : Prop where
  /-- The flag of the write barrier can be read. -/
  flag : Shown G.p.readable 4 (barrierFlag, 4)
  /-- `newobject` returns a zeroed object. The type gives its size. -/
  newObject : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n al : Nat),
    Ready G S r m [(r 2 + 8#64, 8)] [] G.deep G.fee → Within S.I (r 10, 48) →
    readLE S.start (r 10) 8 = BitVec.ofNat 64 n → n ≤ 4096 → n % al = 0 → 8 % al = 0 →
    Leads G.p G.lib ⟨0x29f40#64, r, m⟩
      (Returned G ⟨0x29f40#64, r, m⟩ [(r 2 + 8#64, 8)] G.fee fun q heap =>
        Fresh G m heap [] (q 10, n) ∧ Owned G.p.readable G.p.writable al (q 10, n) ∧
          Zeros heap (q 10) n)
  /-- `gcWriteBarrier1` returns room for one pointer. -/
  barrier1 : Barrier G 0x81e18#64 8
  /-- `gcWriteBarrier2` returns room for two pointers. -/
  barrier2 : Barrier G 0x81e28#64 16
  /-- `gcWriteBarrier3` returns room for three pointers. -/
  barrier3 : Barrier G 0x81e38#64 24
  /-- `gcWriteBarrier4` returns room for four pointers. -/
  barrier4 : Barrier G 0x81e48#64 32
  /-- `gcWriteBarrier5` returns room for five pointers. -/
  barrier5 : Barrier G 0x81e58#64 40
  /-- `wbMove` notes the pointers of the object at X11 and of the value at X12,
  which will replace it. X10 has their type. -/
  barrierMove : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n : Nat),
    Ready G S r m [(r 2 + 8#64, 24)] [(r 11, n), (r 12, n)] G.deep 0 → Within S.I (r 10, 48) →
    readLE S.start (r 10) 8 = BitVec.ofNat 64 n → n ≤ 4096 → Shown G.p.readable 8 (r 11, n) →
    Shown G.p.readable 8 (r 12, n) →
    Leads G.p G.lib ⟨0x2a590#64, r, m⟩
      (Returned G ⟨0x2a590#64, r, m⟩ [(r 2 + 8#64, 24)] 0 fun _ _ => True)
  /-- `makeslice` returns zeroed elements. X10 has their type, X11 the length
  and X12 the capacity. The cost of a large object grows with its size. -/
  makeSlice : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n len cap al : Nat),
    Ready G S r m [(r 2 + 8#64, 24)] [] G.deep (G.fee + 2 * (n * cap)) → Within S.I (r 10, 48) →
    readLE S.start (r 10) 8 = BitVec.ofNat 64 n → r 11 = BitVec.ofNat 64 len →
    r 12 = BitVec.ofNat 64 cap → n < 2 ^ 32 → len ≤ cap → cap < 2 ^ 32 → n * cap ≤ 2 ^ 32 →
    n % al = 0 → 8 % al = 0 →
    Leads G.p G.lib ⟨0x7e360#64, r, m⟩
      (Returned G ⟨0x7e360#64, r, m⟩ [(r 2 + 8#64, 24)] (G.fee + 2 * (n * cap)) fun q heap =>
        Fresh G m heap [] (q 10, n * cap) ∧
          Owned G.p.readable G.p.writable al (q 10, n * cap) ∧ Zeros heap (q 10) (n * cap))
  /-- `convT` copies a value that has pointers. -/
  convT : Box G 0x26e48#64
  /-- `convTnoptr` copies a value without pointers. -/
  convTnoptr : Box G 0x26e98#64
  /-- `convT32` stores four bytes. -/
  convT32 : BoxWord G 0x26f58#64 4
  /-- `convT64` stores eight bytes. -/
  convT64 : BoxWord G 0x7a388#64 8
  /-- `memmove` copies X12 bytes from X11 to X10. -/
  memmove : ∀ (S : Given) (r : Nat → Word) (m : Memory) (n : Nat),
    Ready G S r m [(r 10, n)] [(r 11, n)] G.deep 0 → r 12 = BitVec.ofNat 64 n → n < 2 ^ 32 →
    Owned G.p.readable G.p.writable 1 (r 10, n) → Shown G.p.readable 1 (r 11, n) →
    Leads G.p G.lib ⟨0x81fc0#64, r, m⟩
      (Returned G ⟨0x81fc0#64, r, m⟩ [(r 10, n)] 0 fun _ heap =>
        Copy m heap (r 10) (r 11) n)
  /-- `fmt.Sprintf` returns a new string. The format is a string constant of the
  binary, and X12 points to `k` arguments. Nothing is said about the text. -/
  sprintf : ∀ (S : Given) (r : Nat → Word) (m : Memory) (l : List (Word × Nat)) (k : Nat),
    Ready G S r m [(r 2 + 8#64, 40)] ((r 12, 16 * k) :: l) G.deep G.fee →
    0x450000 ≤ (r 10).toNat ∧ (r 10).toNat + (r 11).toNat ≤ 0x60b8a1 ∧ (r 11).toNat ≤ 4096 →
    r 13 = BitVec.ofNat 64 k → r 14 = BitVec.ofNat 64 k → k ≤ 8 →
    Shown G.p.readable 8 (r 12, 16 * k) →
    (∀ i < k, Printable G m l (readLE m (r 12 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 12 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨0xcccf0#64, r, m⟩
      (Returned G ⟨0xcccf0#64, r, m⟩ [(r 2 + 8#64, 40)] G.fee fun q heap =>
        (q 11).toNat ≤ 2 ^ 16 ∧ Fresh G m heap [] (q 10, (q 11).toNat) ∧
          Owned G.p.readable G.p.writable 1 (q 10, (q 11).toNat))

end BtcLean.Impl.ISA.RV64.Go
