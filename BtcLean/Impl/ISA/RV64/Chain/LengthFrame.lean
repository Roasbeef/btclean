import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.SizePrefix

/-!
  # The frame of Core's size computation on RV64

  `SerializeTransaction` writes to a stream that only counts. Its parts add
  the sizes of the inputs, the outputs and the witness stacks. Between them the
  function keeps the same frame.

  Checked claims:
  * `ScriptAt.size`: the word in a script object gives the size of the script
    in both forms of storage.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Core (Storage)
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {cell counter a b w w' : Word} {m heap : Memory}
  {r u : Nat → Word} {bytes : List UInt8}

/-- A list of bytes with its prefix. -/
def packedSize (n : Nat) : Nat := prefixSize n + n

/-- What the caller provides: a stack, a stream and a counter. -/
structure Site (p : Permissions) (counter : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the function that it calls. -/
  stack : Owned p.readable p.writable 8 (r 2 - 160#64, 160)
  /-- The address of the counter in the stream object. -/
  stream : Shown p.readable 8 (r 11 + 8#64, 8)
  /-- Its value. -/
  target : readLE m (r 11 + 8#64) 8 = counter
  /-- The counter. -/
  count : Owned p.readable p.writable 8 (counter, 8)
  /-- The stack is new. -/
  one : Apart (r 2 - 160#64, 160) (r 11 + 8#64, 8)
  /-- The counter is not on the stack. -/
  two : Apart (r 2 - 160#64, 160) (counter, 8)
  /-- The counter is not in the stream object. -/
  three : Apart (counter, 8) (r 11 + 8#64, 8)

/-- The frame of the function. The counter has the value `w`. -/
structure Measuring (p : Permissions) (lib : Library) (cell counter : Word)
    (r : Nat → Word) (m : Memory) (w : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The constants for the counts. -/
  inverses : Inverses p heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 128#64
  /-- The stream object. -/
  u20 : u 20 = r 11
  /-- The address of the guard. -/
  u25 : u 25 = cell
  /-- The address of the counter. -/
  u27 : u 27 = counter
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = readLE heap cell 8
  /-- The current size. -/
  total : readLE heap counter 8 = w
  /-- Everything else is unchanged. -/
  changes : Changes [(counter, 8), (r 2 - 160#64, 160)] m heap

/-- The registers between the parts of the function: the flag for witnesses,
the end of the inputs, the transaction, the first input and the number of
inputs. -/
structure Fields (flag last tx first count : Word) (u : Nat → Word) : Prop where
  /-- Whether to write witnesses. -/
  u9 : u 9 = flag
  /-- The end of the inputs. -/
  u18 : u 18 = last
  /-- The transaction. -/
  u19 : u 19 = tx
  /-- The first input. -/
  u21 : u 21 = first
  /-- The number of inputs. -/
  u23 : u 23 = count

/-- The run is at `pc` with these registers and this memory. -/
def Reached (pc : Word) (hold : (Nat → Word) → Memory → Prop) (t : State) : Prop :=
  t.pc = pc ∧ hold t.regs t.mem

/-- A run that is already there. -/
theorem reached {pc : Word} {hold : (Nat → Word) → Memory → Prop} (h : hold u heap) :
    Leads p lib ⟨pc, u, heap⟩ (Reached pc hold) := .done ⟨rfl, h⟩

/-- The size of a script behind the word in its object. The code subtracts 29
if the bytes are not inline. -/
theorem ScriptAt.size (h : ScriptAt p a bytes m) : ∃ v, readLE m (a + 28#64) 4 = v ∧
    ((v.setWidth 32).signExtend 64 = BitVec.ofNat 64 bytes.length ∧ bytes.length ≤ 28 ∨
      28 < ((v.setWidth 32).signExtend 64).toNat ∧
        (((v.setWidth 32).signExtend 64 + 18446744073709551587#64).setWidth 32).signExtend 64 =
          BitVec.ofNat 64 bytes.length) := by
  obtain ⟨_, small, data, stored, _⟩ := h
  refine ⟨_, rfl, ?_⟩
  rcases stored with ⟨size, short, _⟩ | ⟨size, _⟩
  · rw [show readLE m (a + 28#64) 4 = _ from size]
    exact .inl ⟨by rw [word, narrow_ofNat, signed_small small], short⟩
  · rw [show readLE m (a + 28#64) 4 = _ from size]
    exact .inr (Core.Count.externalS small)

/-- Only zero is the word zero. -/
theorem ofNat_zero {n : Nat} (small : n < 2 ^ 64) (eq : BitVec.ofNat 64 n = 0#64) :
    n = 0 := by
  have := congrArg BitVec.toNat eq
  rwa [toNat_small small] at this

/-- Two shifts clear the upper half. -/
theorem up_down {n : Nat} (small : n < 2 ^ 32) :
    BitVec.ofNat 64 n <<< 32 >>> 32 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

end BtcLean.Impl.ISA.RV64.Chain
