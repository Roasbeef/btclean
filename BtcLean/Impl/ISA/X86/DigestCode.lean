import BtcLean.Impl.ISA.X86.HashRoutine
import BtcLean.Impl.ISA.X86.NipRun
import BtcLean.Impl.ISA.X86.StackMethod

/-!
  # The shape of btcd's hash opcodes on x86-64

  The five functions for the hash opcodes have the same calls. The function
  removes the top item, allocates an array and calls the hash function. Then it
  copies the digest to the array and pushes the array.
-/

namespace BtcLean.Impl.ISA.X86.Digest

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame of the function while it holds the item. The return address lies
at the offset `f`. -/
abbrev saved (f : Nat) (x : Item) (vm link : Word) : Fields :=
  [(f - 24, 8, x.ptr), (f - 40, 8, word x.bytes.length), (f - 32, 8, word x.cap), (f + 40, 8, vm),
    (f, 8, link)]

/-- After the call of the hash function the code copies the digest from the
frame to the new array. -/
def CopyStep (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (base : Word)
    (f wide hashed copied : Nat) : Prop :=
  ∀ {sp g link vm obj : Word} {depth cost : Nat} {first : Memory} {s : State}
    {digest : List UInt8},
    Kept p H ⟨f, 40⟩ sp g depth I start first [(f - 16, 8, obj), (f + 40, 8, vm), (f, 8, link)] cost
      s.mem → Runs (base + word hashed) sp g s → HoldsDigest sp wide digest s.mem →
    GoOwned p H ⟨sp, depth, f + 48⟩ I obj wide s.mem →
    (∀ i, i < wide → ¬H.live first (obj + word i)) → CheckedArrives p s fun u =>
      Runs (base + word copied) sp g u ∧
      Kept p H ⟨f, 40⟩ sp g depth I start first [(f - 16, 8, obj), (f + 40, 8, vm), (f, 8, link)]
        cost u.mem ∧
      HoldsDigest obj wide digest u.mem ∧ GoOwned p H ⟨sp, depth, f + 48⟩ I obj wide u.mem ∧
      u.regs 1 = obj

/-- At the end the code pushes the array and returns nil. -/
def PushStep (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory) (base : Word)
    (f wide copied : Nat) : Prop :=
  ∀ {rs : List (Word × Nat)} {sp g link vm main : Word} {depth cost slots : Nat}
    {first : Memory} {s : State} {x : Item} {xs : List Item},
    StackStage p H ⟨f, 40⟩ rs sp g depth I start first (vm + 288) main slots
      [(f - 16, 8, x.ptr), (f + 40, 8, vm), (f, 8, link)] cost xs s.mem →
    x.bytes.length = wide → x.cap = wide → Quiet p I start → link.toNat < 2 ^ 47 →
    Runs (base + word copied) sp g s → s.regs 1 = x.ptr → xs.length < slots →
    CheckedArrives p s fun u => Runs link (sp + word (f + 8)) g u ∧ u.regs 0 = 0 ∧
      StackStage p H ⟨f, 40⟩ rs sp g depth I start first (vm + 288) main slots [] cost (x :: xs)
        u.mem

/-- The code at `base` of a hash opcode whose return address lies at the offset
`f` of its frame. It allocates an array of the type `type`, calls `callee` and
copies `wide` bytes. The numbers `popped`, `made` and `hashed` are the return
points of the calls, and `copied` follows the copy. -/
structure DigestCode (p : Permissions) (H : GoHeap) (I : Word → Prop) (start : Memory)
    (base type callee : Word) (f wide popped made hashed copied : Nat) : Prop where
  /-- The function asks for the top item. -/
  opens : ∀ {sp g link vm : Word} {depth : Nat} {first : Memory} {s : State},
    Kept p H ⟨f, 40⟩ sp g depth I start first [(f, 8, link)] 0 s.mem → 8 ≤ depth →
    Runs base (sp + word f) g s → s.regs 6 = vm → UserSpan p.readable vm 1 →
    CheckedArrives p s fun u => ∃ m,
      Kept p H ⟨f, 40⟩ sp g depth I start first [(f + 40, 8, vm), (f, 8, link)] 0 m ∧
      Enters btcdAMD64NipNBase (base + word popped) sp g m u ∧ u.regs 0 = vm + 288 ∧ u.regs 3 = 0
  /-- It returns the error of an empty stack. -/
  bad : ∀ {sp g link : Word} {depth cost : Nat} {first : Memory} {s : State} {l : Fields},
    Kept p H ⟨f, 40⟩ sp g depth I start first l cost s.mem → (f, 8, link) ∈ l →
    link.toNat < 2 ^ 47 → Runs (base + word popped) sp g s → s.regs 7 ≠ 0 →
    CheckedArrives p s fun u => Runs link (sp + word (f + 8)) g u ∧ u.mem = s.mem ∧ u.regs 0 ≠ 0
  /-- It saves the item and asks for an array. -/
  save : ∀ {sp g link vm : Word} {depth cost : Nat} {first : Memory} {s : State} {x : Item},
    Kept p H ⟨f, 40⟩ sp g depth I start first [(f + 40, 8, vm), (f, 8, link)] cost s.mem →
    8 ≤ depth → Runs (base + word popped) sp g s → Nip.Popped x s.regs →
    CheckedArrives p s fun u => ∃ m,
      Kept p H ⟨f, 40⟩ sp g depth I start first (saved f x vm link) cost m ∧
      Enters btcdAMD64NewObjectBase (base + word made) sp g m u ∧ u.regs 0 = type
  /-- It asks for the hash of the item. -/
  ask : ∀ {sp g link vm obj : Word} {depth cost : Nat} {first : Memory} {s : State} {x : Item},
    Kept p H ⟨f, 40⟩ sp g depth I start first (saved f x vm link) cost s.mem → 8 ≤ depth →
    Runs (base + word made) sp g s → s.regs 0 = obj → CheckedArrives p s fun u => ∃ m,
      Kept p H ⟨f, 40⟩ sp g depth I start first [(f - 16, 8, obj), (f + 40, 8, vm), (f, 8, link)]
        cost m ∧
      Enters callee (base + word hashed) sp g m u ∧ u.regs 0 = x.ptr ∧
      u.regs 3 = word x.bytes.length ∧ u.regs 1 = word x.cap
  /-- It copies the digest to the array. -/
  copy : CopyStep p H I start base f wide hashed copied
  /-- It pushes the array and returns nil. -/
  push : PushStep p H I start base f wide copied
  /-- The return points are canonical. -/
  canonical : (base + word popped).toNat < 2 ^ 47 ∧ (base + word made).toNat < 2 ^ 47 ∧
    (base + word hashed).toNat < 2 ^ 47

end BtcLean.Impl.ISA.X86.Digest
