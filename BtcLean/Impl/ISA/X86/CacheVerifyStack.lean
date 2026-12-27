import BtcLean.Impl.ISA.Ranges
import BtcLean.Impl.ISA.StackNested
import BtcLean.Impl.ISA.X86.CacheVerifyHeld
import BtcLean.Impl.ISA.X86.CacheVerifyTexts
import BtcLean.Impl.ISA.X86.StackRoom

/-!
  # The stack of Core's caching verifiers on x86-64

  CachingTransactionSignatureChecker overrides the two functions that verify
  a signature. The one for ECDSA has a frame of 88 bytes and the one for
  Schnorr a frame of 104 bytes. They compute the entry of the signature, look
  it up in the cache and call the function of the base class when the cache
  does not have it.

  Checked claim:
  * One block of the stack gives each callee its environment.
-/

namespace BtcLean.Impl.ISA.X86.CacheVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SignatureCache)
open Core (CacheSeat)
open CoreSha (Service)
open Eval.WitnessHash (below)
open Hasher (Routine Env)
open StackBlock (Within spots)

/-- The stack block of a verifier with a frame of `n` bytes, up to its call of
the base class. It holds the return link, the frame, the frame of the function
that computes the entry and 4 KiB below it. -/
abbrev block (n : Nat) : Word × Nat := (18446744073709547352#64, 4264 + n + 8)

/-- The part of the block that a verifier writes. -/
abbrev owned (n : Nat) : Word × Nat := (18446744073709547352#64, 4264 + n)

variable {p : Permissions} {R E Q : Routine} {sp d guard this a : Word} {m heap : Memory}
  {z y : Word × Nat} {seat : CacheSeat} {cache : SignatureCache} {os rs : List (Word × Nat)}
  {n : Nat}

/-- Every range of the block without the link is writable. -/
theorem own (room : StackRoom p 4264 n 8 sp) (fit : Within (owned n) os) :
    ∀ q ∈ spots sp os, UserSpan p.writable q.1 q.2 := by
  intro q mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  refine room.store o.1 o.2 ((Nat.add_le_add_right (le_of_eq ?_) _).trans (fit o inside))
  rw [BitVec.sub_eq_add_neg]
  exact congrArg (fun x => (o.1 + x).toNat)
    (by decide : BitVec.ofNat 64 4264 = -18446744073709547352#64)

/-- Listed offsets lie in the written part of the block. -/
theorem owned_part (fit : Within (owned n) os) {q : Word × Nat} (mem : q ∈ spots sp os) :
    Part q (sp + (owned n).1, (owned n).2) := by
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  have := Part.at_ (s := (sp + (owned n).1, (owned n).2)) (o.1 - (owned n).1) o.2 (fit o inside)
  rwa [BitVec.add_assoc, BitVec.add_comm (owned n).1, BitVec.sub_add_cancel] at this

/-- The environment of a routine whose frame starts at offset `d`. -/
theorem env (room : StackRoom p 4264 n 8 sp)
    (text : Mapped Q.base Q.code m ∧ UserSpan p.executable Q.base Q.code.size)
    (services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size)
    (fit : (d + below.1 + 4264#64).toNat + Q.size ≤ 4264 + n) (even : d.toNat % 16 = 0) :
    Env Q p (sp + d) m := by
  refine ⟨text, services, ?_, ?_, ?_⟩
  · have := room.aligned
    rw [BitVec.toNat_add]
    omega
  · rw [BitVec.add_assoc]; exact room.load _ _ (fit.trans (Nat.le_add_right _ _))
  · rw [BitVec.add_assoc]; exact room.store _ _ fit

/-- The stack of a callee whose frame starts at offset `d`. -/
theorem nested {size : Nat} (room : StackRoom p 4264 n 8 sp)
    (fit : (d + below.1 + 4264#64).toNat + (4104 + size + 8) ≤ 4264 + n) (even : d.toNat % 16 = 0) :
    StackRoom p 4104 size 8 (sp + d) := by
  have low : sp + d - BitVec.ofNat 64 4104 = sp + (d + below.1) := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have := room.aligned
    rw [BitVec.toNat_add]
    omega
  · rw [low]; exact room.load _ _ (fit.trans (Nat.le_add_right _ _))
  · rw [low]; exact room.store _ _ (by omega)

end BtcLean.Impl.ISA.X86.CacheVerify
