import BtcLean.Impl.ISA.X86.Chain.Go.Call
import BtcLean.Impl.ISA.X86.Chain.Go.Printable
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
open BtcLean.Impl.ISA.RV64.Go (Given Fresh Held Scratch Unseen)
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

/-- The entry `at_` copies a value to a new object. RAX has its type, and RBX
points to it. -/
def Box (G : Program) (at_ : Word) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n al : Nat),
    Ready G S r m [(r 4 + 8#64, 16)] [(r 3, n)] G.deep G.fee → Within S.I (r 0, 48) →
    readLE S.start (r 0) 8 = BitVec.ofNat 64 n → n ≤ 4096 → n % al = 0 → 8 % al = 0 →
    Shown (reads G.p) al (r 3, n) →
    Leads G.p G.lib ⟨at_, r, f, m, fs⟩
      (Returned G ⟨at_, r, f, m, fs⟩ [(r 4 + 8#64, 16)] G.fee fun q heap =>
        Fresh G.base m heap [] (q 0, n) ∧ Owned (reads G.p) (writes G.p) al (q 0, n) ∧
          Copy m heap (q 0) (r 3) n)

/-- The entry `at_` stores the low `n` bytes of RAX. The result may point to a
shared table of small numbers, so nobody may write it. -/
def BoxWord (G : Program) (at_ : Word) (n : Nat) : Prop :=
  ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word), Ready G S r m
    [(r 4 + 8#64, 8)] [] G.deep G.fee →
    Leads G.p G.lib ⟨at_, r, f, m, fs⟩
      (Returned G ⟨at_, r, f, m, fs⟩ [(r 4 + 8#64, 8)] G.fee fun q heap =>
        q 0 ≠ 0#64 ∧ Held G.base (r 4) heap (q 0, n) ∧ Unseen G.base m (q 0, n) ∧
          Shown (reads G.p) n (q 0, n) ∧ (readLE heap (q 0) n).toNat = (r 0).toNat % 256 ^ n)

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
  /-- `gcWriteBarrier3` returns room for three pointers. -/
  barrier3 : Barrier G 0x490220#64 24
  /-- `gcWriteBarrier4` returns room for four pointers. -/
  barrier4 : Barrier G 0x490240#64 32
  /-- `gcWriteBarrier5` returns room for five pointers. -/
  barrier5 : Barrier G 0x490260#64 40
  /-- `wbMove` notes the pointers of the object at RBX and of the value at RCX,
  which will replace it. RAX has their type. -/
  barrierMove : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat),
    Ready G S r m [(r 4 + 8#64, 24)] [(r 3, n), (r 1, n)] G.deep 0 → Within S.I (r 0, 48) →
    readLE S.start (r 0) 8 = BitVec.ofNat 64 n → n ≤ 4096 → Shown (reads G.p) 8 (r 3, n) →
    Shown (reads G.p) 8 (r 1, n) →
    Leads G.p G.lib ⟨0x4223c0#64, r, f, m, fs⟩
      (Returned G ⟨0x4223c0#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun _ _ => True)
  /-- `makeslice` returns zeroed elements. RAX has their type, RBX the length
  and RCX the capacity. The cost of a large object grows with its size. -/
  makeSlice : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n len cap al :
    Nat),
    Ready G S r m [(r 4 + 8#64, 24)] [] G.deep (G.fee + 2 * (n * cap)) → Within S.I (r 0, 48) →
    readLE S.start (r 0) 8 = BitVec.ofNat 64 n → r 3 = BitVec.ofNat 64 len →
    r 1 = BitVec.ofNat 64 cap → n < 2 ^ 32 → len ≤ cap → cap < 2 ^ 32 → n * cap ≤ 2 ^ 32 →
    n % al = 0 → 8 % al = 0 →
    Leads G.p G.lib ⟨0x48adc0#64, r, f, m, fs⟩
      (Returned G ⟨0x48adc0#64, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (G.fee + 2 * (n * cap))
        fun q heap =>
        Fresh G.base m heap [] (q 0, n * cap) ∧
          Owned (reads G.p) (writes G.p) al (q 0, n * cap) ∧ Zeros heap (q 0) (n * cap))
  /-- `convT` copies a value that has pointers. -/
  convT : Box G 0x41de00#64
  /-- `convTnoptr` copies a value without pointers. -/
  convTnoptr : Box G 0x41de80#64
  /-- `convT32` stores four bytes. -/
  convT32 : BoxWord G 0x41df80#64 4
  /-- `convT64` stores eight bytes. -/
  convT64 : BoxWord G 0x485e20#64 8
  /-- `memmove` copies RCX bytes from RBX to RAX. -/
  memmove : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat),
    Ready G S r m [(r 0, n)] [(r 3, n)] G.deep 0 → r 1 = BitVec.ofNat 64 n → n < 2 ^ 32 →
    Owned (reads G.p) (writes G.p) 1 (r 0, n) → Shown (reads G.p) 1 (r 3, n) →
    Leads G.p G.lib ⟨0x490940#64, r, f, m, fs⟩
      (Returned G ⟨0x490940#64, r, f, m, fs⟩ [(r 0, n)] 0 fun _ heap =>
        Copy m heap (r 0) (r 3) n)
  /-- `fmt.Sprintf` returns a new string. The format is a string constant of the
  binary, and RCX points to `k` arguments. Nothing is said about the text. -/
  sprintf : ∀ (S : Given) (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (l : List
    (Word × Nat)) (k : Nat),
    Ready G S r m [(r 4 + 8#64, 40)] ((r 1, 16 * k) :: l) G.deep G.fee →
    0x977000 ≤ (r 0).toNat ∧ (r 0).toNat + (r 3).toNat ≤ 0xb29c39 ∧ (r 3).toNat ≤ 4096 →
    r 7 = BitVec.ofNat 64 k → r 6 = BitVec.ofNat 64 k → k ≤ 8 →
    Shown (reads G.p) 8 (r 1, 16 * k) →
    (∀ i < k, Printable G m l (readLE m (r 1 + BitVec.ofNat 64 (16 * i + 8)) 8)
      (readLE m (r 1 + BitVec.ofNat 64 (16 * i)) 8)) →
    Leads G.p G.lib ⟨0x4f2660#64, r, f, m, fs⟩
      (Returned G ⟨0x4f2660#64, r, f, m, fs⟩ [(r 4 + 8#64, 40)] G.fee fun q heap =>
        (q 3).toNat ≤ 2 ^ 16 ∧ Fresh G.base m heap [] (q 0, (q 3).toNat) ∧
          Owned (reads G.p) (writes G.p) 1 (q 0, (q 3).toNat))

end BtcLean.Impl.ISA.X86.Go
